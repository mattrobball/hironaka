/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/
module

public import Hironaka.Resolution.Analytic.Kol07Thm45.DoubledDatumLabels
public import Hironaka.Resolution.Analytic.Kol07Thm45.CoproductGluedFamily
import Hironaka.Resolution.Analytic.Kol07Thm45.CoproductLevelPair
import Hironaka.Resolution.Analytic.Kol07Thm45.CoproductMixedTransition
import Hironaka.Resolution.Analytic.Kol07Thm45.CoproductPadIdentityPiece
import Hironaka.Resolution.Analytic.Kol07Thm45.LocalResolutionHomOnComp
import Hironaka.Resolution.Analytic.Kol07Thm45.PadReadingOpens
import Hironaka.Resolution.Analytic.Kol07Thm45.RigidOverLocalResolution
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The compatibility of the piece traces along the gluing

Kollár's agreement of the centres on the overlaps, (37.2) in [Kol07, Proposition 37, proof]. The
coproduct member of a label is traced on every piece (`pieceTrace`), and `gluedMembersOn`
(`CoproductGluedFamily.lean`) glues the traces into a family on the glued local resolution once
they are compatible along the transitions with the identity labelling (`LabelledCompat`).
Compatibility of a pair of pieces is a POINTWISE matter
(`compatClosedSubspaces_pair_of_forall_exists_isoOver`,
`Hironaka/Resolution/Analytic/Kol07Thm45/Glue/OverRigidity.lean`): at each point of the gluing open
an isomorphism over `X` of the parts over a neighbourhood carrying the one trace to the other, with
the rigidity of the piece map over that neighbourhood (`rigidOver_pieceToSpace`, the only use of
`hind`).

* `exists_isoOver_pieces_of_sum` (the conjugation lemma): at a point of the domains of a piece of
  `D₁` and a piece of `D₂`, the mixed-pair transition of the doubled datum `sumPadData D₁ D₂` —
  an isomorphism over `X` between the parts over `P` of the two PADDED pieces' local resolutions
  carrying the doubled run's member of every label — conjugated by the piece isomorphisms of the
  padding identities (restricted over `P`, `Hom.restrictTo`) is an isomorphism over `X` between
  the parts over `P` of the two UNPADDED pieces' local resolutions carrying, for every label `σ`
  of the doubled run, the `⊤`-extended trace `sumLabelTrace` of `D₂` on the second piece to that
  of `D₁` on the first (`comap_resIn_sumPadData_inl/_inr`, the label embeddings' clauses, the
  padding identity's member clause and squares).
* `labelledCompat_pieceTrace`: the piece traces are compatible with the identity labelling — at
  the diagonal pair `(D, D)` with the padded reading opens `padReadingOpens`, the padding
  identities from `padIdentityOn` read at the reading opens of the gluing
  (`exists_padIdentity_of_padPreimageOpens_eq`), the two label embeddings, the conjugation lemma at
  a point of the gluing open, and the label coherence `label_route_eq_of_ne_top`
  (`DoubledDatumLabels.lean`) to read the doubled run's label `lab₁ (o₁.symm l)` as the label `l`
  on both pieces; a label whose member is the unit ideal has all its traces equal to the unit
  ideal and needs no coherence.

Not in the sources beyond Kollár's proof; bookkeeping.
-/

public noncomputable section

open CategoryTheory TopologicalSpace Set AnalyticSpace
open KLocallyRingedSpace Hironaka.Manifold
open scoped Manifold ContDiff

universe u

namespace Hironaka.Manifold.LocalEmbeddingData

variable {𝕜 : Type} [RCLike 𝕜] {X : AnalyticSpace.{u} 𝕜}

private lemma mem_comap_of_comp_eq {A B Y : KLocallyRingedSpace.{u} 𝕜}
    {f : A ⟶ B} {pA : A ⟶ Y} {pB : B ⟶ Y} (hf : f ≫ pB = pA) (P : Opens Y) :
    ∀ a ∈ Opens.comap ⟨KLocallyRingedSpace.Hom.toFun pA, Hom.continuous_toFun _⟩ P,
      KLocallyRingedSpace.Hom.toFun f a ∈
        Opens.comap ⟨KLocallyRingedSpace.Hom.toFun pB, Hom.continuous_toFun _⟩ P :=
  fun a ha =>
    (congrArg (fun z => z ∈ (P : Set Y))
      (congrFun (congrArg KLocallyRingedSpace.Hom.toFun hf) a)).mpr ha

private lemma restrictTo_comp_restrictTo_eq_id {A B : KLocallyRingedSpace.{u} 𝕜}
    (f : A ⟶ B) (g : B ⟶ A) (hfg : f ≫ g = 𝟙 A)
    (U : Opens A) (U' : Opens B)
    (h : ∀ a ∈ U, KLocallyRingedSpace.Hom.toFun f a ∈ U')
    (h' : ∀ b ∈ U', KLocallyRingedSpace.Hom.toFun g b ∈ U) :
    Hom.restrictTo f U U' h ≫ Hom.restrictTo g U' U h' = 𝟙 _ := by
  have hK : (Hom.restrictTo f U U' h ≫ Hom.restrictTo g U' U h') ≫ ofRestrict A U =
      𝟙 _ ≫ ofRestrict A U := by
    rw [Category.assoc, Hom.restrictTo_comp_ofRestrict, ← Category.assoc,
      Hom.restrictTo_comp_ofRestrict, Category.assoc, hfg, Category.comp_id, Category.id_comp]
  have hmono : Mono (ofRestrict A U).1 :=
    AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.mono _
  exact KLocallyRingedSpace.Hom.ext ((@cancel_mono _ _ _ _ _ (ofRestrict A U).1 hmono _ _).mp
    (congrArg (·.1) hK))

private lemma comap_sumLabelTrace_eq {U : Set X} (D : LocalEmbeddingData 𝕜 X U)
    (bed : BEDanFamStar.{u} 𝕜) (hbed : bed.IsEmbeddedDesing)
    (V : ∀ i : D.ι, Opens (pieceAmbient.{u} 𝕜 (D.embedding i).G))
    (hV : ∀ i, IsCompact (closure (V i : Set (pieceAmbient.{u} 𝕜 (D.embedding i).G))))
    {ι' Λ : Type u} [LinearOrder ι'] [LinearOrder Λ]
    {Zp Zs Zpᵢ : AnalyticSpace.{u} 𝕜}
    (o : ι' ≃o D.sigmaIndex bed V hV) (lab : ι' ↪o Λ)
    (ψ : Zp ⟶ bed.localResolutionOn D.sigmaTriple D.domBEDan_sigmaTriple (D.ambImage V)
      (D.isCompact_closure_ambImage V hV))
    (memP : ι' → ClosedSubspace Zp)
    (hmem : ∀ k, QuotientSpace.comap ψ.1 (D.sigmaMembers bed V hV hbed (o k)) = memP k)
    (inS : Zp ⟶ Zs) (memS : Λ → ClosedSubspace Zs)
    (hlab : ∀ k, QuotientSpace.comap inS.1 (memS (lab k)) = memP k)
    (hlab' : ∀ σ, σ ∉ Set.range lab → QuotientSpace.comap inS.1 (memS σ) = ⊤)
    (i : D.ι) (ψᵢ : Zpᵢ ⟶ (D.embedding i).localResolution bed (V i) (hV i))
    (resPᵢ : Zpᵢ ⟶ Zp) (resSᵢ : Zpᵢ ⟶ Zs)
    (hsq : resPᵢ ≫ ψ = ψᵢ ≫ D.resIn bed V hV hbed i)
    (hR : ∀ C : ClosedSubspace Zs,
      QuotientSpace.comap resSᵢ.1 C = QuotientSpace.comap resPᵢ.1 (QuotientSpace.comap inS.1 C))
    (σ : Λ) :
    QuotientSpace.comap ψᵢ.1 (D.sumLabelTrace bed V hV hbed o lab i σ) =
      QuotientSpace.comap resSᵢ.1 (memS σ) := by
  by_cases h : σ ∈ Set.range lab
  · obtain ⟨k, rfl⟩ := h
    have s1 := D.sumLabelTrace_lab bed V hV hbed o lab i k
    have s2 := (QuotientSpace.comap_comp (D.resIn bed V hV hbed i).1
      (D.sigmaMembers bed V hV hbed (o k)) ψᵢ.1).symm
    have s3 : ψᵢ.1 ≫ (D.resIn bed V hV hbed i).1 = resPᵢ.1 ≫ ψ.1 :=
      (congrArg (·.1) hsq).symm
    have s4 := QuotientSpace.comap_comp ψ.1 (D.sigmaMembers bed V hV hbed (o k)) resPᵢ.1
    exact (congrArg (QuotientSpace.comap ψᵢ.1) s1).trans (s2.trans
      ((congrArg (fun φ => QuotientSpace.comap φ (D.sigmaMembers bed V hV hbed (o k))) s3).trans
      (s4.trans ((congrArg (QuotientSpace.comap resPᵢ.1)
        ((hmem k).trans (hlab k).symm)).trans (hR (memS (lab k))).symm))))
  · have hT := D.sumLabelTrace_of_not_mem_range bed V hV hbed o lab i h
    have hR2 := (congrArg (QuotientSpace.comap resPᵢ.1) (hlab' σ h)).trans
      (QuotientSpace.comap_top_idealSheaf _)
    exact ((congrArg (QuotientSpace.comap ψᵢ.1) hT).trans
      (QuotientSpace.comap_top_idealSheaf _)).trans ((hR (memS σ)).trans hR2).symm

private lemma comap_conjugate_restrictTo
    {A₁ B₁ B₂ A₂ : KLocallyRingedSpace.{u} 𝕜}
    {U₁ : Opens A₁} {V₁ : Opens B₁} {V₂ : Opens B₂} {U₂ : Opens A₂}
    {ψᵢ' : A₁ ⟶ B₁} {ψᵢK : B₁ ⟶ A₁} (hψᵢ₂ : ψᵢ' ≫ ψᵢK = 𝟙 A₁)
    {ψⱼK : B₂ ⟶ A₂}
    (hmᵢ : ∀ a ∈ U₁, KLocallyRingedSpace.Hom.toFun ψᵢ' a ∈ V₁)
    (hmⱼ : ∀ b ∈ V₂, KLocallyRingedSpace.Hom.toFun ψⱼK b ∈ U₂)
    (θ : B₁.restrictOpen V₁ ⟶ B₂.restrictOpen V₂)
    {C₁ : Manifold.IdealSheaf A₁.1.𝒪} {C₂ : Manifold.IdealSheaf A₂.1.𝒪}
    {M₁ : Manifold.IdealSheaf B₁.1.𝒪} {M₂ : Manifold.IdealSheaf B₂.1.𝒪}
    (hT₁ : QuotientSpace.comap ψᵢK.1 C₁ = M₁)
    (hT₂ : QuotientSpace.comap ψⱼK.1 C₂ = M₂)
    (hcl : QuotientSpace.comap θ.1 (QuotientSpace.comap (ofRestrict B₂ V₂).1 M₂) =
      QuotientSpace.comap (ofRestrict B₁ V₁).1 M₁) :
    QuotientSpace.comap
        ((Hom.restrictTo ψᵢ' U₁ V₁ hmᵢ ≫ θ ≫ Hom.restrictTo ψⱼK V₂ U₂ hmⱼ) ≫
          ofRestrict A₂ U₂).1 C₂ =
      QuotientSpace.comap (ofRestrict A₁ U₁).1 C₁ := by
  let rᵢ := Hom.restrictTo ψᵢ' U₁ V₁ hmᵢ
  let rⱼ := Hom.restrictTo ψⱼK V₂ U₂ hmⱼ
  have e1 : ((rᵢ ≫ θ ≫ rⱼ) ≫ ofRestrict _ _).1 =
      rᵢ.1 ≫ θ.1 ≫ (ofRestrict _ _).1 ≫ ψⱼK.1 := by
    have : (rᵢ ≫ θ ≫ rⱼ) ≫ ofRestrict _ _ = rᵢ ≫ θ ≫ (ofRestrict _ _ ≫ ψⱼK) := by
      rw [Category.assoc, Category.assoc, Hom.restrictTo_comp_ofRestrict]
    exact congrArg (·.1) this
  have e2 : (rᵢ ≫ ofRestrict _ _).1 ≫ ψᵢK.1 = (ofRestrict _ _).1 := by
    have : rᵢ ≫ ofRestrict _ _ ≫ ψᵢK = ofRestrict _ _ := by
      rw [← Category.assoc, Hom.restrictTo_comp_ofRestrict, Category.assoc, hψᵢ₂,
        Category.comp_id]
    exact congrArg (·.1) this
  have s1 := congrArg (fun φ => QuotientSpace.comap φ C₂) e1
  have s2 := (QuotientSpace.comap_comp (θ.1 ≫ (ofRestrict _ _).1 ≫ ψⱼK.1) C₂ rᵢ.1).trans
    (congrArg (QuotientSpace.comap rᵢ.1) ((QuotientSpace.comap_comp ((ofRestrict _ _).1 ≫ ψⱼK.1)
      C₂ θ.1).trans
      (congrArg (QuotientSpace.comap θ.1) (QuotientSpace.comap_comp ψⱼK.1 C₂ (ofRestrict _ _).1))))
  have s3 := congrArg (QuotientSpace.comap rᵢ.1)
    ((congrArg (fun C => QuotientSpace.comap θ.1 (QuotientSpace.comap (ofRestrict _ _).1 C))
        hT₂).trans
      (hcl.trans (congrArg (QuotientSpace.comap (ofRestrict _ _).1) hT₁.symm)))
  have s4 := (QuotientSpace.comap_comp (ofRestrict _ _).1
    (QuotientSpace.comap ψᵢK.1 C₁) rᵢ.1).symm.trans
    (QuotientSpace.comap_comp ψᵢK.1 C₁ (rᵢ.1 ≫ (ofRestrict _ _).1)).symm
  have s5 := congrArg (fun φ => QuotientSpace.comap φ C₁) e2
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

section Conjugation

variable {U₁ U₂ : Set X} (D₁ : LocalEmbeddingData 𝕜 X U₁) (D₂ : LocalEmbeddingData 𝕜 X U₂)
  (bed : BEDanFamStar.{u} 𝕜) (hbed : bed.IsEmbeddedDesing)
  (W₁ : ∀ i : D₁.ι, Opens (pieceAmbient.{u} 𝕜 ((D₁.padLeftData D₂.n).embedding i).G))
  (hW₁ : ∀ i, IsCompact (closure (W₁ i : Set (pieceAmbient.{u} 𝕜
    ((D₁.padLeftData D₂.n).embedding i).G))))
  (W₂ : ∀ j : D₂.ι, Opens (pieceAmbient.{u} 𝕜 ((D₂.padRightData D₁.n).embedding j).G))
  (hW₂ : ∀ j, IsCompact (closure (W₂ j : Set (pieceAmbient.{u} 𝕜
    ((D₂.padRightData D₁.n).embedding j).G))))
  (V₁ : ∀ i : D₁.ι, Opens (pieceAmbient.{u} 𝕜 (D₁.embedding i).G))
  (hV₁ : ∀ i, IsCompact (closure (V₁ i : Set (pieceAmbient.{u} 𝕜 (D₁.embedding i).G))))
  (V₂ : ∀ j : D₂.ι, Opens (pieceAmbient.{u} 𝕜 (D₂.embedding j).G))
  (hV₂ : ∀ j, IsCompact (closure (V₂ j : Set (pieceAmbient.{u} 𝕜 (D₂.embedding j).G))))

/-- **The mixed-pair transition of the doubled datum, conjugated by the padding identities of the
two pieces** ((37.2) in [Kol07, Proposition 37, proof]) — at a point `x` of the domains of the
piece `i` of `D₁` and the piece `j` of `D₂` (read at the reading opens `V₁`, `V₂` carried by the
padded ones `W₁`, `W₂`: `hpre₁`, `hpre₂`), an open `P ∋ x` inside both domains and an isomorphism
over `X` between the parts over `P` of the two pieces' local resolutions carrying, for every label
`σ` of the doubled run, the `⊤`-extended trace of `D₂` on the piece `j` to that of `D₁` on the
piece `i`. The binders are the conjuncts of `exists_padIdentity_of_padPreimageOpens_eq` for the
two padded copies (`o`, `ψ` with the member clause `hmem`, and per piece an isomorphism over the
piece with the square `resIn⁺ i ≫ ψ = ψᵢ ≫ resIn i`) and the two label embeddings with their
clauses. -/
theorem exists_isoOver_pieces_of_sum
    (hpre₁ : D₁.padPreimageOpens (Fin.castAddEmb D₂.n) W₁ = V₁)
    (hpre₂ : D₂.padPreimageOpens (Fin.natAddEmb D₁.n) W₂ = V₂)
    (o₁ : (D₁.padLeftData D₂.n).sigmaIndex bed W₁ hW₁ ≃o D₁.sigmaIndex bed V₁ hV₁)
    (ψ₁ : bed.localResolutionOn (D₁.padLeftData D₂.n).sigmaTriple
        (D₁.padLeftData D₂.n).domBEDan_sigmaTriple ((D₁.padLeftData D₂.n).ambImage W₁)
        ((D₁.padLeftData D₂.n).isCompact_closure_ambImage W₁ hW₁) ⟶
        bed.localResolutionOn D₁.sigmaTriple D₁.domBEDan_sigmaTriple (D₁.ambImage V₁)
        (D₁.isCompact_closure_ambImage V₁ hV₁))
    (hmem₁ : ∀ σp, QuotientSpace.comap ψ₁.1 (D₁.sigmaMembers bed V₁ hV₁ hbed (o₁ σp)) =
      (D₁.padLeftData D₂.n).sigmaMembers bed W₁ hW₁ hbed σp)
    (hpiece₁ : ∀ i, ∃ ψᵢ :
        ((D₁.padLeftData D₂.n).embedding i).localResolution bed (W₁ i) (hW₁ i) ⟶
        (D₁.embedding i).localResolution bed (V₁ i) (hV₁ i),
      IsIso ψᵢ ∧
      ψᵢ ≫ (D₁.embedding i).localResolutionToPiece bed (V₁ i) (hV₁ i) =
        ((D₁.padLeftData D₂.n).embedding i).localResolutionToPiece bed (W₁ i) (hW₁ i) ∧
      (D₁.padLeftData D₂.n).resIn bed W₁ hW₁ hbed i ≫ ψ₁ = ψᵢ ≫ D₁.resIn bed V₁ hV₁ hbed i)
    (o₂ : (D₂.padRightData D₁.n).sigmaIndex bed W₂ hW₂ ≃o D₂.sigmaIndex bed V₂ hV₂)
    (ψ₂ : bed.localResolutionOn (D₂.padRightData D₁.n).sigmaTriple
        (D₂.padRightData D₁.n).domBEDan_sigmaTriple ((D₂.padRightData D₁.n).ambImage W₂)
        ((D₂.padRightData D₁.n).isCompact_closure_ambImage W₂ hW₂) ⟶
        bed.localResolutionOn D₂.sigmaTriple D₂.domBEDan_sigmaTriple (D₂.ambImage V₂)
        (D₂.isCompact_closure_ambImage V₂ hV₂))
    (hmem₂ : ∀ σp, QuotientSpace.comap ψ₂.1 (D₂.sigmaMembers bed V₂ hV₂ hbed (o₂ σp)) =
      (D₂.padRightData D₁.n).sigmaMembers bed W₂ hW₂ hbed σp)
    (hpiece₂ : ∀ j, ∃ ψⱼ :
        ((D₂.padRightData D₁.n).embedding j).localResolution bed (W₂ j) (hW₂ j) ⟶
        (D₂.embedding j).localResolution bed (V₂ j) (hV₂ j),
      IsIso ψⱼ ∧
      ψⱼ ≫ (D₂.embedding j).localResolutionToPiece bed (V₂ j) (hV₂ j) =
        ((D₂.padRightData D₁.n).embedding j).localResolutionToPiece bed (W₂ j) (hW₂ j) ∧
      (D₂.padRightData D₁.n).resIn bed W₂ hW₂ hbed j ≫ ψ₂ = ψⱼ ≫ D₂.resIn bed V₂ hV₂ hbed j)
    (lab₁ : (D₁.padLeftData D₂.n).sigmaIndex bed W₁ hW₁ ↪o
      (sumPadData D₁ D₂).sigmaIndex bed (sumPadOpens D₁ D₂ W₁ W₂)
        (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂))
    (hlab₁ : ∀ k, QuotientSpace.comap (sumInlResIn D₁ D₂ W₁ W₂ bed hW₁ hW₂ hbed).1
      ((sumPadData D₁ D₂).sigmaMembers bed (sumPadOpens D₁ D₂ W₁ W₂)
        (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂) hbed (lab₁ k)) =
      (D₁.padLeftData D₂.n).sigmaMembers bed W₁ hW₁ hbed k)
    (hlab₁' : ∀ σ, σ ∉ Set.range lab₁ →
      QuotientSpace.comap (sumInlResIn D₁ D₂ W₁ W₂ bed hW₁ hW₂ hbed).1
        ((sumPadData D₁ D₂).sigmaMembers bed (sumPadOpens D₁ D₂ W₁ W₂)
          (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂) hbed σ) = ⊤)
    (lab₂ : (D₂.padRightData D₁.n).sigmaIndex bed W₂ hW₂ ↪o
      (sumPadData D₁ D₂).sigmaIndex bed (sumPadOpens D₁ D₂ W₁ W₂)
        (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂))
    (hlab₂ : ∀ k, QuotientSpace.comap (sumInrResIn D₁ D₂ W₁ W₂ bed hW₁ hW₂ hbed).1
      ((sumPadData D₁ D₂).sigmaMembers bed (sumPadOpens D₁ D₂ W₁ W₂)
        (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂) hbed (lab₂ k)) =
      (D₂.padRightData D₁.n).sigmaMembers bed W₂ hW₂ hbed k)
    (hlab₂' : ∀ σ, σ ∉ Set.range lab₂ →
      QuotientSpace.comap (sumInrResIn D₁ D₂ W₁ W₂ bed hW₁ hW₂ hbed).1
        ((sumPadData D₁ D₂).sigmaMembers bed (sumPadOpens D₁ D₂ W₁ W₂)
          (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂) hbed σ) = ⊤)
    (i : D₁.ι) (j : D₂.ι) (x : X) (hxi : x ∈ D₁.pieceDom i (V₁ i)) (hxj : x ∈ D₂.pieceDom j (V₂
        j)) :
    ∃ P : Opens X, x ∈ P ∧ P ≤ D₁.pieceDom i (V₁ i) ⊓ D₂.pieceDom j (V₂ j) ∧
      ∃ θ' : ((D₁.embedding i).localResolution bed (V₁ i) (hV₁
          i)).toKLocallyRingedSpace.restrictOpen
            (Opens.comap ⟨KLocallyRingedSpace.Hom.toFun (D₁.pieceToSpace bed i (V₁ i) (hV₁ i)),
              Hom.continuous_toFun _⟩ P) ⟶
          ((D₂.embedding j).localResolution bed (V₂ j) (hV₂ j)).toKLocallyRingedSpace.restrictOpen
            (Opens.comap ⟨KLocallyRingedSpace.Hom.toFun (D₂.pieceToSpace bed j (V₂ j) (hV₂ j)),
              Hom.continuous_toFun _⟩ P),
        IsIso θ' ∧
        ofRestrict _ _ ≫ D₁.pieceToSpace bed i (V₁ i) (hV₁ i) =
          (θ' ≫ ofRestrict _ _) ≫ D₂.pieceToSpace bed j (V₂ j) (hV₂ j) ∧
        ∀ σ : (sumPadData D₁ D₂).sigmaIndex bed (sumPadOpens D₁ D₂ W₁ W₂)
            (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂),
          QuotientSpace.comap (θ' ≫ ofRestrict _ _).1
            (D₂.sumLabelTrace bed V₂ hV₂ hbed o₂ lab₂ j σ) =
          QuotientSpace.comap (ofRestrict _ _).1 (D₁.sumLabelTrace bed V₁ hV₁ hbed o₁ lab₁ i σ)
              := by
  -- the sum's domains are the data's
  have hdomi : (sumPadData D₁ D₂).pieceDom (Sum.inl i) (W₁ i) = D₁.pieceDom i (V₁ i) := by
    change (D₁.padAlongData (Fin.castAddEmb D₂.n)).pieceDom i (W₁ i) = _
    rw [D₁.pieceDom_padAlongData (Fin.castAddEmb D₂.n) W₁ i, hpre₁]
  have hdomj : (sumPadData D₁ D₂).pieceDom (Sum.inr j) (W₂ j) = D₂.pieceDom j (V₂ j) := by
    change (D₂.padAlongData (Fin.natAddEmb D₁.n)).pieceDom j (W₂ j) = _
    rw [D₂.pieceDom_padAlongData (Fin.natAddEmb D₁.n) W₂ j, hpre₂]
  have hxi' : x ∈ (sumPadData D₁ D₂).pieceDom (Sum.inl i) (W₁ i) := by rw [hdomi]; exact hxi
  have hxj' : x ∈ (sumPadData D₁ D₂).pieceDom (Sum.inr j) (W₂ j) := by rw [hdomj]; exact hxj
  obtain ⟨P, hxP, hPl, hPr, θ, hθ, hover, hcl⟩ :=
    exists_mixedTransition_sumPadData D₁ D₂ bed hbed W₁ hW₁ W₂ hW₂ i j x hxi' hxj'
  obtain ⟨ψᵢ, hψᵢ, hpᵢ, hsqᵢ⟩ := hpiece₁ i
  obtain ⟨ψⱼ, hψⱼ, hpⱼ, hsqⱼ⟩ := hpiece₂ j
  -- the K-typed piece isomorphisms, in the sum's spelling of the padded pieces
  let ψᵢK : (((sumPadData D₁ D₂).embedding (Sum.inl i)).localResolution bed (W₁ i)
      (hW₁ i)).toKLocallyRingedSpace ⟶
      ((D₁.embedding i).localResolution bed (V₁ i) (hV₁ i)).toKLocallyRingedSpace := ψᵢ
  let ψⱼK : (((sumPadData D₁ D₂).embedding (Sum.inr j)).localResolution bed (W₂ j)
      (hW₂ j)).toKLocallyRingedSpace ⟶
      ((D₂.embedding j).localResolution bed (V₂ j) (hV₂ j)).toKLocallyRingedSpace := ψⱼ
  let ψᵢ' : ((D₁.embedding i).localResolution bed (V₁ i) (hV₁ i)).toKLocallyRingedSpace ⟶
      (((sumPadData D₁ D₂).embedding (Sum.inl i)).localResolution bed (W₁ i)
        (hW₁ i)).toKLocallyRingedSpace := @inv (AnalyticSpace.{u} 𝕜) _ _ _ ψᵢ hψᵢ
  let ψⱼ' : ((D₂.embedding j).localResolution bed (V₂ j) (hV₂ j)).toKLocallyRingedSpace ⟶
      (((sumPadData D₁ D₂).embedding (Sum.inr j)).localResolution bed (W₂ j)
        (hW₂ j)).toKLocallyRingedSpace := @inv (AnalyticSpace.{u} 𝕜) _ _ _ ψⱼ hψⱼ
  have hψᵢ₁ : ψᵢK ≫ ψᵢ' = 𝟙 _ := @IsIso.hom_inv_id (AnalyticSpace.{u} 𝕜) _ _ _ ψᵢ hψᵢ
  have hψᵢ₂ : ψᵢ' ≫ ψᵢK = 𝟙 _ := @IsIso.inv_hom_id (AnalyticSpace.{u} 𝕜) _ _ _ ψᵢ hψᵢ
  have hψⱼ₁ : ψⱼK ≫ ψⱼ' = 𝟙 _ := @IsIso.hom_inv_id (AnalyticSpace.{u} 𝕜) _ _ _ ψⱼ hψⱼ
  have hψⱼ₂ : ψⱼ' ≫ ψⱼK = 𝟙 _ := @IsIso.inv_hom_id (AnalyticSpace.{u} 𝕜) _ _ _ ψⱼ hψⱼ
  -- the piece isomorphisms lie over `X`
  have hoverᵢ : ψᵢK ≫ D₁.pieceToSpace bed i (V₁ i) (hV₁ i) =
      (sumPadData D₁ D₂).pieceToSpace bed (Sum.inl i) (W₁ i) (hW₁ i) :=
    (Category.assoc _ _ _).symm.trans (congrArg (fun f => CategoryStruct.comp f (ofRestrict _ _))
      hpᵢ)
  have hoverⱼ : ψⱼK ≫ D₂.pieceToSpace bed j (V₂ j) (hV₂ j) =
      (sumPadData D₁ D₂).pieceToSpace bed (Sum.inr j) (W₂ j) (hW₂ j) :=
    (Category.assoc _ _ _).symm.trans (congrArg (fun f => CategoryStruct.comp f (ofRestrict _ _))
      hpⱼ)
  have hoverᵢ' : ψᵢ' ≫ (sumPadData D₁ D₂).pieceToSpace bed (Sum.inl i) (W₁ i) (hW₁ i) =
      D₁.pieceToSpace bed i (V₁ i) (hV₁ i) := by
    rw [← hoverᵢ, ← Category.assoc, hψᵢ₂, Category.id_comp]
  have hoverⱼ' : ψⱼ' ≫ (sumPadData D₁ D₂).pieceToSpace bed (Sum.inr j) (W₂ j) (hW₂ j) =
      D₂.pieceToSpace bed j (V₂ j) (hV₂ j) := by
    rw [← hoverⱼ, ← Category.assoc, hψⱼ₂, Category.id_comp]
  -- the parts over `P` and the restricted isomorphisms
  have hmᵢ := mem_comap_of_comp_eq hoverᵢ' P
  have hmᵢp := mem_comap_of_comp_eq hoverᵢ P
  have hmⱼ := mem_comap_of_comp_eq hoverⱼ P
  have hmⱼ' := mem_comap_of_comp_eq hoverⱼ' P
  let rᵢ := Hom.restrictTo ψᵢ' _ _ hmᵢ
  let rᵢp := Hom.restrictTo ψᵢK _ _ hmᵢp
  let rⱼ := Hom.restrictTo ψⱼK _ _ hmⱼ
  let rⱼ' := Hom.restrictTo ψⱼ' _ _ hmⱼ'
  have hrᵢ : IsIso rᵢ := ⟨⟨rᵢp,
    restrictTo_comp_restrictTo_eq_id ψᵢ' ψᵢK hψᵢ₂ _ _ hmᵢ hmᵢp,
    restrictTo_comp_restrictTo_eq_id ψᵢK ψᵢ' hψᵢ₁ _ _ hmᵢp hmᵢ⟩⟩
  have hrⱼ : IsIso rⱼ := ⟨⟨rⱼ',
    restrictTo_comp_restrictTo_eq_id ψⱼK ψⱼ' hψⱼ₁ _ _ hmⱼ hmⱼ',
    restrictTo_comp_restrictTo_eq_id ψⱼ' ψⱼK hψⱼ₂ _ _ hmⱼ' hmⱼ⟩⟩
  have := hθ
  refine ⟨P, hxP, le_inf (hPl.trans_eq hdomi) (hPr.trans_eq hdomj), rᵢ ≫ θ ≫ rⱼ, inferInstance,
    ?_, ?_⟩
  · -- over `X`
    have eK1 : (rᵢ ≫ θ ≫ rⱼ) ≫ ofRestrict _ _ = rᵢ ≫ θ ≫ (ofRestrict _ _ ≫ ψⱼK) := by
      rw [Category.assoc, Category.assoc, Hom.restrictTo_comp_ofRestrict]
    rw [eK1]
    simp only [Category.assoc]
    rw [hoverⱼ, ← Category.assoc θ, ← hover, ← Category.assoc, Hom.restrictTo_comp_ofRestrict,
      Category.assoc, hoverᵢ']
  · -- the members of every sum label
    intro σ
    have hT₁ := comap_sumLabelTrace_eq D₁ bed hbed V₁ hV₁ o₁ lab₁ ψ₁
      ((D₁.padLeftData D₂.n).sigmaMembers bed W₁ hW₁ hbed) hmem₁
      (sumInlResIn D₁ D₂ W₁ W₂ bed hW₁ hW₂ hbed)
      ((sumPadData D₁ D₂).sigmaMembers bed (sumPadOpens D₁ D₂ W₁ W₂)
        (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂) hbed)
      hlab₁ hlab₁' i ψᵢ ((D₁.padLeftData D₂.n).resIn bed W₁ hW₁ hbed i)
      ((sumPadData D₁ D₂).resIn bed (sumPadOpens D₁ D₂ W₁ W₂)
        (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂) hbed (Sum.inl i))
      hsqᵢ (comap_resIn_sumPadData_inl D₁ D₂ W₁ W₂ bed hW₁ hW₂ hbed i) σ
    have hT₂ := comap_sumLabelTrace_eq D₂ bed hbed V₂ hV₂ o₂ lab₂ ψ₂
      ((D₂.padRightData D₁.n).sigmaMembers bed W₂ hW₂ hbed) hmem₂
      (sumInrResIn D₁ D₂ W₁ W₂ bed hW₁ hW₂ hbed)
      ((sumPadData D₁ D₂).sigmaMembers bed (sumPadOpens D₁ D₂ W₁ W₂)
        (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂) hbed)
      hlab₂ hlab₂' j ψⱼ ((D₂.padRightData D₁.n).resIn bed W₂ hW₂ hbed j)
      ((sumPadData D₁ D₂).resIn bed (sumPadOpens D₁ D₂ W₁ W₂)
        (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂) hbed (Sum.inr j))
      hsqⱼ (comap_resIn_sumPadData_inr D₁ D₂ W₁ W₂ bed hW₁ hW₂ hbed j) σ
    exact comap_conjugate_restrictTo hψᵢ₂ hmᵢ hmⱼ θ hT₁ hT₂ (hcl σ)

end Conjugation

section Compat

variable {U : Set X} (D : LocalEmbeddingData 𝕜 X U) (bed : BEDanFamStar.{u} 𝕜)
  (Γ : D.ResolutionGluing bed) (hbed : bed.IsEmbeddedDesing)

/-- **The piece traces of the coproduct members are compatible along the gluing with the identity
labelling** ((37.2) in [Kol07, Proposition 37, proof]) — the hypothesis `hc` of `gluedMembersOn`
and `exists_gluedMembers_resolutionOn` (`CoproductGluedFamily.lean`). `hind` enters only through
the rigidity of the piece maps (`rigidOver_pieceToSpace`). -/
theorem labelledCompat_pieceTrace (hind : LocalResolutionIndependentOn X bed) :
    Γ.glue.LabelledCompat (pieceTrace D bed Γ hbed) (fun _ σ => σ) := by
  apply labelledCompat_pieceTrace_of_compat
  intro l i j
  -- the padded reading opens of the doubled datum
  let W₁ : ∀ i : D.ι, Opens (pieceAmbient.{u} 𝕜 ((D.padLeftData D.n).embedding i).G) :=
    fun i => padReadingOpens (Fin.castAddEmb D.n) (D.embedding i).G (Γ.W i)
  let W₂ : ∀ i : D.ι, Opens (pieceAmbient.{u} 𝕜 ((D.padRightData D.n).embedding i).G) :=
    fun i => padReadingOpens (Fin.natAddEmb D.n) (D.embedding i).G (Γ.W i)
  have hW₁ : ∀ i, IsCompact (closure (W₁ i : Set (pieceAmbient.{u} 𝕜
      ((D.padLeftData D.n).embedding i).G))) :=
    fun i => isCompact_closure_padReadingOpens _ _ (Γ.W i) (Γ.isCompact_closure_W i)
  have hW₂ : ∀ i, IsCompact (closure (W₂ i : Set (pieceAmbient.{u} 𝕜
      ((D.padRightData D.n).embedding i).G))) :=
    fun i => isCompact_closure_padReadingOpens _ _ (Γ.W i) (Γ.isCompact_closure_W i)
  have hpre₁ : D.padPreimageOpens (Fin.castAddEmb D.n) W₁ = Γ.W :=
    funext fun i => preimageOpens_padExt_padReadingOpens _ _ (Γ.W i)
  have hpre₂ : D.padPreimageOpens (Fin.natAddEmb D.n) W₂ = Γ.W :=
    funext fun i => preimageOpens_padExt_padReadingOpens _ _ (Γ.W i)
  -- the padding identities read at `Γ.W`, and the label embeddings of the doubled run
  obtain ⟨o₁, ψ₁, hψ₁, hmem₁, hpiece₁⟩ := D.exists_padIdentity_of_padPreimageOpens_eq
    (Fin.castAddEmb D.n) W₁ hW₁ bed hbed Γ.W Γ.isCompact_closure_W
    (D.padIdentityOn (Fin.castAddEmb D.n) W₁ hW₁ bed hbed) hpre₁
  obtain ⟨o₂, ψ₂, hψ₂, hmem₂, hpiece₂⟩ := D.exists_padIdentity_of_padPreimageOpens_eq
    (Fin.natAddEmb D.n) W₂ hW₂ bed hbed Γ.W Γ.isCompact_closure_W
    (D.padIdentityOn (Fin.natAddEmb D.n) W₂ hW₂ bed hbed) hpre₂
  obtain ⟨lab₁, hlab₁, hlab₁'⟩ :=
    exists_orderEmbedding_comap_sumInlResIn_sigmaMembers D D W₁ W₂ bed hW₁ hW₂ hbed
  obtain ⟨lab₂, hlab₂, hlab₂'⟩ :=
    exists_orderEmbedding_comap_sumInrResIn_sigmaMembers D D W₁ W₂ bed hW₁ hW₂ hbed
  -- the pointwise criterion, supplied point by point by the conjugation lemma at the diagonal pair
  refine Γ.glue.compatClosedSubspaces_pair_of_forall_exists_isoOver
    (fun i => pieceTrace D bed Γ hbed i l) i j fun y hy => ?_
  have hy' : KLocallyRingedSpace.Hom.toFun (D.pieceToSpace bed i (Γ.W i)
        (Γ.isCompact_closure_W i)) y ∈ D.pieceDom i (Γ.W i) ∧
      KLocallyRingedSpace.Hom.toFun (D.pieceToSpace bed i (Γ.W i) (Γ.isCompact_closure_W i)) y ∈
        D.pieceDom j (Γ.W j) := hy
  obtain ⟨P, hxP, hP, θ', hθ', hover', hcl'⟩ := D.exists_isoOver_pieces_of_sum D bed hbed W₁ hW₁
    W₂ hW₂ Γ.W Γ.isCompact_closure_W Γ.W Γ.isCompact_closure_W hpre₁ hpre₂ o₁ ψ₁ hmem₁ hpiece₁
    o₂ ψ₂ hmem₂ hpiece₂ lab₁ hlab₁ hlab₁' lab₂ hlab₂ hlab₂' i j _ hy'.1 hy'.2
  refine ⟨P, hP, hxP, D.rigidOver_pieceToSpace bed Γ.W Γ.isCompact_closure_W hbed hind i P
    (hP.trans inf_le_left), θ', hθ', hover', ?_⟩
  by_cases hl : D.sigmaMembers bed Γ.W Γ.isCompact_closure_W hbed l = ⊤
  · -- a trivial label: every piece trace is the unit ideal
    have h1 : pieceTrace D bed Γ hbed j l = ⊤ :=
      (congrArg (QuotientSpace.comap _) hl).trans (QuotientSpace.comap_top_idealSheaf _)
    have h2 : pieceTrace D bed Γ hbed i l = ⊤ :=
      (congrArg (QuotientSpace.comap _) hl).trans (QuotientSpace.comap_top_idealSheaf _)
    exact (congrArg (QuotientSpace.comap _) h1).trans ((QuotientSpace.comap_top_idealSheaf _).trans
      ((congrArg (QuotientSpace.comap _) h2).trans (QuotientSpace.comap_top_idealSheaf _)).symm)
  · -- a non-trivial label: the two label routes agree (`label_route_eq_of_ne_top`)
    have hσ := D.label_route_eq_of_ne_top bed hbed W₁ hW₁ W₂ hW₂ Γ.W Γ.isCompact_closure_W hpre₁
      hpre₂ o₁ ψ₁ hψ₁ hmem₁ o₂ ψ₂ hψ₂ hmem₂ lab₁ hlab₁ hlab₁' lab₂ hlab₂ hlab₂' l hl
    have h1 : pieceTrace D bed Γ hbed i l =
        D.sumLabelTrace bed Γ.W Γ.isCompact_closure_W hbed o₁ lab₁ i (lab₁ (o₁.symm l)) :=
      ((D.sumLabelTrace_lab bed Γ.W Γ.isCompact_closure_W hbed o₁ lab₁ i (o₁.symm l)).trans
        (congrArg (fun m => QuotientSpace.comap (D.resIn bed Γ.W Γ.isCompact_closure_W hbed i).1
          (D.sigmaMembers bed Γ.W Γ.isCompact_closure_W hbed m)) (o₁.apply_symm_apply l))).symm
    have h2' : pieceTrace D bed Γ hbed j l =
        D.sumLabelTrace bed Γ.W Γ.isCompact_closure_W hbed o₂ lab₂ j (lab₂ (o₂.symm l)) :=
      ((D.sumLabelTrace_lab bed Γ.W Γ.isCompact_closure_W hbed o₂ lab₂ j (o₂.symm l)).trans
        (congrArg (fun m => QuotientSpace.comap (D.resIn bed Γ.W Γ.isCompact_closure_W hbed j).1
          (D.sigmaMembers bed Γ.W Γ.isCompact_closure_W hbed m)) (o₂.apply_symm_apply l))).symm
    have h2 : pieceTrace D bed Γ hbed j l =
        D.sumLabelTrace bed Γ.W Γ.isCompact_closure_W hbed o₂ lab₂ j (lab₁ (o₁.symm l)) :=
      h2'.trans (congrArg (D.sumLabelTrace bed Γ.W Γ.isCompact_closure_W hbed o₂ lab₂ j) hσ.symm)
    exact (congrArg (QuotientSpace.comap _) h2).trans ((hcl' _).trans
      (congrArg (QuotientSpace.comap _) h1.symm))

end Compat

end Hironaka.Manifold.LocalEmbeddingData
