/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/
module

public import Hironaka.Resolution.Analytic.Kol07Thm45.CoproductSumData
public import Hironaka.Resolution.Analytic.Kol07Thm45.AmbientLift
import Hironaka.AnalyticSpace.Glue.Normalize
import Hironaka.Manifold.Exhaustion
import Hironaka.Manifold.FiniteSuccession.Functor.PullbackTriple
import Hironaka.Resolution.Analytic.Kol07Thm45.FixedRunDevice
import Hironaka.Resolution.Analytic.Kol07Thm45.LocalResolutionRestrict
import Hironaka.Resolution.Analytic.Kol07Thm45.LocalResolutionShear
import Hironaka.Resolution.Analytic.Kol07Thm45.MixedTransitionOpens
import Hironaka.Resolution.Analytic.Kol07Thm45.RestrictSetIncl
import Hironaka.Resolution.Analytic.Kol07Thm45.ShearBaseOpens
import Hironaka.Resolution.Analytic.Kol07Thm45.ShearOverX
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The mixed-pair transition of the common datum

Two adjacent levels `D₁`, `D₂` of the exhaustion are read on ONE common datum
`S := sumPadData D₁ D₂` (the pieces of `D₁` padded on the right by `D₂.n` coordinates, the pieces
of `D₂` padded on the left by `D₁.n`, summed; `CoproductSumData.lean`), whose single run carries
the common labels ([Kol07, Proposition 37, proof]). At a point `x` of the domains of a piece `i`
of the first level and a piece `j` of the second, **the mixed-pair transition** is an isomorphism
over `X` between the parts over an open `P ∋ x` of the two padded pieces' local resolutions, under
which the common run's member of EVERY label on piece `j` pulls back to its member of the SAME
label on piece `i` — the agreement of the centres on the overlaps, (37.2) in
[Kol07, Proposition 37, proof].

The construction: restrict both pieces to the common open `O' = pieceDom i ⊓ pieceDom j`, take the
shear `g` of [Kol07, Lemma 39] between the padded restricted pieces at `x`
(`exists_padded_equivalence_hom_point`, `LocalResolutionShear.lean`, with its ideal identity `hI`,
its morphism identity `hmor` and its point clause `hpt`), read the shear's domain `N₀` as ONE
admissible input `T₀` with two open embeddings `u = sigmaMk (inl i) ∘ ι₁⁺ ∘ ι_{W₁'}` and
`v = sigmaMk (inr j) ∘ ι₂⁺ ∘ ι_{W₂'} ∘ g` into the sum's coproduct ambient — both pull the
coproduct triple back to `T₀` (by `hI`) — and shrink to a relatively compact `W₀ ∋ p₀`. The
fixed-run device (`FixedRunDevice.lean`) identifies the local resolution `Y₀` of `T₀|W₀` with the
parts of the two pieces' local resolutions over `P := domOpens (ι₁⁺ ι_{W₁'} W₀)` through the two
open immersions `localResolutionHomOn` (`isoOfRangeEq`, the ranges by
`MixedTransitionOpens.lean`), the two spellings of the base open agree by `ShearBaseOpens.lean`,
and the members correspond by the device's synchronisation. The over-`X` clause is the
closed-subspace identity of `ShearOverX.lean` read through `resIn_comp_localResolutionMapOn` and
`localResolutionHomOn_comp_map`, the monomorphism `homOfPullbackEq (restrictMap (sigmaMk …))`
cancelled.

Three generic category lemmas do the associativity bookkeeping (`comp_eq_of_over_ambient`,
`transition_over_eq_of_parts`, `comp_ofRestrict_eq_of_inv_comp`). The transition is used by
`CoproductGluedFamilyCompat.lean`, `CoproductLevelPair.lean` and `DoubledDatumLabels.lean`. Not in
the sources beyond Kollár's proof; bookkeeping.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Set AnalyticSpace
open KLocallyRingedSpace
open scoped Manifold ContDiff

universe u

namespace CategoryTheory

variable {𝒞 : Type*} [Category 𝒞]

/-- The compatibility of a device identification with the maps to the ambient closed subspaces,
before cancelling the monomorphism `Hi` — in any category. -/
theorem comp_eq_of_over_ambient {Y₀ A Yi Ci C₀ Y₁ B₀ : 𝒞} (e : Y₀ ⟶ A) (ofR : A ⟶ Yi)
    (mapi : Yi ⟶ Ci) (Hi : Ci ⟶ C₀) (res : Yi ⟶ Y₁) (map₁ : Y₁ ⟶ C₀)
    (hsq : res ≫ map₁ = mapi ≫ Hi) (φ : Y₀ ⟶ Y₁) (hφ : e ≫ ofR ≫ res = φ) (map₀ : Y₀ ⟶ B₀)
    (Hu : B₀ ⟶ C₀) (hcm : φ ≫ map₁ = map₀ ≫ Hu) (H₁ : B₀ ⟶ Ci) (hHu : Hu = H₁ ≫ Hi) :
    ((e ≫ ofR) ≫ mapi) ≫ Hi = (map₀ ≫ H₁) ≫ Hi := by
  simp only [Category.assoc]
  rw [← hsq, ← Category.assoc ofR res, ← Category.assoc e (ofR ≫ res), hφ, hcm, hHu]

/-- The transition followed by the restriction and the open immersion is the first identification
followed by the second device map. -/
theorem comp_ofRestrict_eq_of_inv_comp {A Y₀ Aj' Aj Yj Y₁ : 𝒞} (e₁h : A ⟶ Y₀) (e₂i : Y₀ ⟶ Aj')
    (ρh : Aj' ⟶ Aj) (ofRj : Aj ⟶ Yj) (ofRj' : Aj' ⟶ Yj) (hρ : ρh ≫ ofRj = ofRj') (res : Yj ⟶ Y₁)
    (φ : Y₀ ⟶ Y₁) (hφ : e₂i ≫ ofRj' ≫ res = φ) :
    (e₁h ≫ e₂i ≫ ρh) ≫ ofRj ≫ res = e₁h ≫ φ := by
  simp only [Category.assoc]
  rw [← Category.assoc ρh, hρ, hφ]

/-- The over-`X` clause of a transition assembled from two identifications of the parts with a
common space, the two maps to the ambient closed subspaces and the agreement of the read-down maps
— in any category. -/
theorem transition_over_eq_of_parts {A Y₀ Yi Yj Aj' Aj Ci Cj B₀ Z : 𝒞}
    (e₁h : A ⟶ Y₀) (e₁i : Y₀ ⟶ A) (he₁ : e₁h ≫ e₁i = 𝟙 A)
    (e₂i : Y₀ ⟶ Aj') (ρh : Aj' ⟶ Aj) (ofRj : Aj ⟶ Yj) (ofRj' : Aj' ⟶ Yj) (hρ : ρh ≫ ofRj = ofRj')
    (ofRi : A ⟶ Yi) (mapi : Yi ⟶ Ci) (POHi : Ci ⟶ Z) (πi : Yi ⟶ Z) (hπi : πi = mapi ≫ POHi)
    (mapj : Yj ⟶ Cj) (POHj : Cj ⟶ Z) (πj : Yj ⟶ Z) (hπj : πj = mapj ≫ POHj)
    (map₀ : Y₀ ⟶ B₀) (H₁ : B₀ ⟶ Ci) (H₂ : B₀ ⟶ Cj)
    (hA₁ : (e₁i ≫ ofRi) ≫ mapi = map₀ ≫ H₁) (hA₂ : (e₂i ≫ ofRj') ≫ mapj = map₀ ≫ H₂)
    (hX₀ : H₁ ≫ POHi = H₂ ≫ POHj) :
    ofRi ≫ πi = ((e₁h ≫ e₂i ≫ ρh) ≫ ofRj) ≫ πj := by
  have hA₁' : e₁i ≫ ofRi ≫ mapi = map₀ ≫ H₁ := (Category.assoc _ _ _).symm.trans hA₁
  have hA₂' : e₂i ≫ ofRj' ≫ mapj = map₀ ≫ H₂ := (Category.assoc _ _ _).symm.trans hA₂
  calc ofRi ≫ πi = (e₁h ≫ e₁i) ≫ ofRi ≫ πi := by rw [he₁, Category.id_comp]
    _ = e₁h ≫ (e₁i ≫ ofRi ≫ mapi) ≫ POHi := by rw [hπi]; simp only [Category.assoc]
    _ = e₁h ≫ (map₀ ≫ H₂) ≫ POHj := by
        rw [hA₁', Category.assoc, hX₀, ← Category.assoc map₀]
    _ = e₁h ≫ (e₂i ≫ ofRj' ≫ mapj) ≫ POHj := by rw [hA₂']
    _ = ((e₁h ≫ e₂i ≫ ρh) ≫ ofRj) ≫ πj := by rw [hπj, ← hρ]; simp only [Category.assoc]

end CategoryTheory

namespace Hironaka.Manifold.LocalEmbeddingData

open _root_.Manifold

variable {𝕜 : Type} [RCLike 𝕜] {X : AnalyticSpace.{u} 𝕜}

section Helpers

private theorem comap_transition_sigmaMembers {A Y₀ Yi Yj Ystar : KLocallyRingedSpace.{u} 𝕜}
    (θ : A ⟶ Yj) (ofRi : A ⟶ Yi)
    (resi : Yi ⟶ Ystar) (resj : Yj ⟶ Ystar) (e₁h : A ⟶ Y₀) (φu φv : Y₀ ⟶ Ystar)
    (k₁ : θ ≫ resj = e₁h ≫ φv) (k₂ : e₁h ≫ φu = ofRi ≫ resi)
    (m : Manifold.IdealSheaf Ystar.1.𝒪)
    (hmem : QuotientSpace.comap φu.1 m = QuotientSpace.comap φv.1 m) :
    QuotientSpace.comap θ.1 (QuotientSpace.comap resj.1 m) =
      QuotientSpace.comap ofRi.1 (QuotientSpace.comap resi.1 m) := by
  have c₁ : QuotientSpace.comap θ.1 (QuotientSpace.comap resj.1 m) =
      QuotientSpace.comap (θ ≫ resj).1 m :=
    (QuotientSpace.comap_comp _ _ _).symm
  have c₂ : QuotientSpace.comap (θ ≫ resj).1 m = QuotientSpace.comap (e₁h ≫ φu).1 m :=
    (congrArg (fun k : A ⟶ Ystar => QuotientSpace.comap k.1 m) k₁).trans
      (((QuotientSpace.comap_comp _ _ _).trans
        (congrArg (QuotientSpace.comap e₁h.1) hmem.symm)).trans
        (QuotientSpace.comap_comp _ _ _).symm)
  have c₃ : QuotientSpace.comap (e₁h ≫ φu).1 m =
      QuotientSpace.comap ofRi.1 (QuotientSpace.comap resi.1 m) :=
    (congrArg (fun k : A ⟶ Ystar => QuotientSpace.comap k.1 m) k₂).trans
      (QuotientSpace.comap_comp _ _ _)
  exact c₁.trans (c₂.trans c₃)

private theorem range_ofRestrict_resIn_eq_range_localResolutionHomOn {U : Set X}
    (D : LocalEmbeddingData 𝕜 X U) (bed : BEDanFamStar.{u} 𝕜) (hbed : bed.IsEmbeddedDesing)
    (W : ∀ k : D.ι, Opens (pieceAmbient.{u} 𝕜 (D.embedding k).G))
    (hW : ∀ k, IsCompact (closure (W k : Set (pieceAmbient.{u} 𝕜 (D.embedding k).G))))
    (k : D.ι) (Q : Opens (pieceAmbient.{u} 𝕜 (D.embedding k).G)) (hQ : Q ≤ W k)
    {M₀ : AnalyticManifold.{u} 𝕜 (Fin D.n → 𝕜)}
    (T₀ : AnalyticTriple (ContinuousLinearEquiv.refl 𝕜 (Fin D.n → 𝕜)) M₀)
    (hT₀ : DomBEDan 𝕜 T₀) (W₀ : Opens M₀) (hW₀ : IsCompact (closure (W₀ : Set M₀)))
    (w : AnalyticMap M₀ D.sigmaAmbient) (hw : IsAnalyticOpenEmbedding w)
    (hpw : T₀.IsPullbackOf D.sigmaTriple w)
    (hwV : ⇑w '' (W₀ : Set M₀) ⊆ (D.ambImage W : Set D.sigmaAmbient))
    (himg : ⇑(sigmaMk (fun l => pieceAmbient.{u} 𝕜 (D.embedding l).G) k) '' (Q : Set _) =
      ⇑w '' (W₀ : Set M₀)) :
    Set.range (KLocallyRingedSpace.Hom.toFun
        (ofRestrict ((D.embedding k).localResolution bed (W k) (hW k)).toKLocallyRingedSpace
            (Opens.comap ⟨KLocallyRingedSpace.Hom.toFun (D.pieceToSpace bed k (W k) (hW k)),
              Hom.continuous_toFun _⟩ ((D.embedding k).domOpens Q)) ≫
          D.resIn bed W hW hbed k)) =
      Set.range (KLocallyRingedSpace.Hom.toFun
        (bed.localResolutionHomOn D.sigmaTriple D.domBEDan_sigmaTriple (D.ambImage W)
          (D.isCompact_closure_ambImage W hW) T₀ hT₀ w hw hpw W₀ hW₀ hwV hbed)) := by
  let V₀ := D.ambImage W
  have hV₀ := D.isCompact_closure_ambImage W hW
  let Ystar := bed.localResolutionOn D.sigmaTriple D.domBEDan_sigmaTriple V₀ hV₀
  let stagept : Ystar → D.sigmaAmbient := fun y =>
    ((bed.seqOn D.sigmaTriple D.domBEDan_sigmaTriple V₀ hV₀).toSuccession.stageMap (Fin.last _)
      ((bed.lastIdealOn D.sigmaTriple D.domBEDan_sigmaTriple V₀ hV₀).toAnalyticSpaceι y)).1
  exact ((D.embedding k).range_ofRestrict_comp_localResolutionHomOn bed D.sigmaTriple
      D.domBEDan_sigmaTriple V₀ hV₀
      (sigmaMk (fun l => pieceAmbient.{u} 𝕜 (D.embedding l).G) k)
      (isAnalyticOpenEmbedding_sigmaMk _ _) (D.isPullbackOf_ambientTriple_sigmaTriple k)
      (W k) (hW k) (D.image_subset_ambImage W k) hbed Q hQ).trans
    ((congrArg (fun s : Set D.sigmaAmbient => {y : Ystar | stagept y ∈ s}) himg).trans
      (bed.range_toFun_localResolutionHomOn D.sigmaTriple D.domBEDan_sigmaTriple V₀ hV₀ T₀ hT₀ w
        hw hpw W₀ hW₀ hwV hbed).symm)

private theorem comp_localResolutionMap_eq_of_over_sigma {U : Set X}
    (D : LocalEmbeddingData 𝕜 X U) (bed : BEDanFamStar.{u} 𝕜) (hbed : bed.IsEmbeddedDesing)
    (W : ∀ k : D.ι, Opens (pieceAmbient.{u} 𝕜 (D.embedding k).G))
    (hW : ∀ k, IsCompact (closure (W k : Set (pieceAmbient.{u} 𝕜 (D.embedding k).G))))
    (k : D.ι) {M₀ : AnalyticManifold.{u} 𝕜 (Fin D.n → 𝕜)}
    (T₀ : AnalyticTriple (ContinuousLinearEquiv.refl 𝕜 (Fin D.n → 𝕜)) M₀)
    (hT₀ : DomBEDan 𝕜 T₀) (W₀ : Opens M₀) (hW₀ : IsCompact (closure (W₀ : Set M₀)))
    (f : AnalyticMap M₀ (pieceAmbient.{u} 𝕜 (D.embedding k).G))
    (hle : ⇑f '' (W₀ : Set M₀) ⊆ (W k : Set _))
    (hpf : T₀.IsPullbackOf (D.embedding k).ambientTriple f)
    (hw : IsAnalyticOpenEmbedding
      ((sigmaMk (fun l => pieceAmbient.{u} 𝕜 (D.embedding l).G) k).comp f))
    (hpw : T₀.IsPullbackOf D.sigmaTriple
      ((sigmaMk (fun l => pieceAmbient.{u} 𝕜 (D.embedding l).G) k).comp f))
    (hwV : ⇑((sigmaMk (fun l => pieceAmbient.{u} 𝕜 (D.embedding l).G) k).comp f) '' (W₀ : Set M₀) ⊆
      (D.ambImage W : Set D.sigmaAmbient))
    {A : KLocallyRingedSpace.{u} 𝕜}
    (e_inv : (bed.localResolutionOn T₀ hT₀ W₀ hW₀).toKLocallyRingedSpace ⟶ A)
    (ofR : A ⟶ ((D.embedding k).localResolution bed (W k) (hW k)).toKLocallyRingedSpace)
    (hφ : e_inv ≫ ofR ≫ D.resIn bed W hW hbed k =
      bed.localResolutionHomOn D.sigmaTriple D.domBEDan_sigmaTriple (D.ambImage W)
        (D.isCompact_closure_ambImage W hW) T₀ hT₀
        ((sigmaMk (fun l => pieceAmbient.{u} 𝕜 (D.embedding l).G) k).comp f) hw hpw W₀ hW₀ hwV
        hbed) :
    (e_inv ≫ ofR) ≫ (D.embedding k).localResolutionMap bed (W k) (hW k) =
      bed.localResolutionMapOn T₀ hT₀ W₀ hW₀ ≫
        IdealSheaf.homOfPullbackEq _ _ (BEDanFamStar.restrictedIdealOn_eq_pullback_restrictMap
          (D.embedding k).ambientTriple (W k) T₀ f W₀ hle hpf) := by
  let V₀ := D.ambImage W
  have hV₀ := D.isCompact_closure_ambImage W hW
  let mk := sigmaMk (fun l => pieceAmbient.{u} 𝕜 (D.embedding l).G) k
  let w := mk.comp f
  let hleV := D.image_subset_ambImage W k
  let hpbk := D.isPullbackOf_ambientTriple_sigmaTriple k
  let mapk := (D.embedding k).localResolutionMap bed (W k) (hW k)
  let mapstar := bed.localResolutionMapOn D.sigmaTriple D.domBEDan_sigmaTriple V₀ hV₀
  let map₀ := bed.localResolutionMapOn T₀ hT₀ W₀ hW₀
  let Hk : ((D.embedding k).restrictedIdeal (W k)).toAnalyticSpace.toKLocallyRingedSpace ⟶
      (BEDanFamStar.restrictedIdealOn D.sigmaTriple V₀).toAnalyticSpace.toKLocallyRingedSpace :=
    IdealSheaf.homOfPullbackEq _ _ (BEDanFamStar.restrictedIdealOn_eq_pullback_restrictMap
      D.sigmaTriple V₀ (D.embedding k).ambientTriple mk (W k) hleV hpbk)
  let Hf : (BEDanFamStar.restrictedIdealOn T₀ W₀).toAnalyticSpace.toKLocallyRingedSpace ⟶
      ((D.embedding k).restrictedIdeal (W k)).toAnalyticSpace.toKLocallyRingedSpace :=
    IdealSheaf.homOfPullbackEq _ _ (BEDanFamStar.restrictedIdealOn_eq_pullback_restrictMap
      (D.embedding k).ambientTriple (W k) T₀ f W₀ hle hpf)
  let Hw : (BEDanFamStar.restrictedIdealOn T₀ W₀).toAnalyticSpace.toKLocallyRingedSpace ⟶
      (BEDanFamStar.restrictedIdealOn D.sigmaTriple V₀).toAnalyticSpace.toKLocallyRingedSpace :=
    IdealSheaf.homOfPullbackEq _ _ (BEDanFamStar.restrictedIdealOn_eq_pullback_restrictMap
      D.sigmaTriple V₀ T₀ w W₀ hwV hpw)
  have hsq : D.resIn bed W hW hbed k ≫ mapstar = mapk ≫ Hk :=
    D.resIn_comp_localResolutionMapOn bed W hW hbed k
  have hcm : bed.localResolutionHomOn D.sigmaTriple D.domBEDan_sigmaTriple V₀ hV₀ T₀ hT₀ w hw hpw
        W₀ hW₀ hwV hbed ≫ mapstar = map₀ ≫ Hw :=
    bed.localResolutionHomOn_comp_map D.sigmaTriple D.domBEDan_sigmaTriple V₀ hV₀ T₀ hT₀ w hw hpw
      W₀ hW₀ hwV hbed
  have hHw : Hw = Hf ≫ Hk :=
    (IdealSheaf.homOfPullbackEq_comp_of_comp_eq (AnalyticMap.restrictMap f W₀ (W k) hle)
      (AnalyticMap.restrictMap mk (W k) V₀ hleV) (AnalyticMap.restrictMap w W₀ V₀ hwV)
      (funext fun _ => rfl)
      (BEDanFamStar.restrictedIdealOn_eq_pullback_restrictMap (D.embedding k).ambientTriple
        (W k) T₀ f W₀ hle hpf)
      (BEDanFamStar.restrictedIdealOn_eq_pullback_restrictMap D.sigmaTriple V₀
        (D.embedding k).ambientTriple mk (W k) hleV hpbk)
      (BEDanFamStar.restrictedIdealOn_eq_pullback_restrictMap D.sigmaTriple V₀
        T₀ w W₀ hwV hpw)).symm
  have hoe := isAnalyticOpenEmbedding_sigmaMk (fun l => pieceAmbient.{u} 𝕜 (D.embedding l).G) k
  have hinj : Function.Injective (AnalyticMap.restrictMap mk (W k) V₀ hleV) :=
    fun p q h => Subtype.ext (hoe.2 (congrArg Subtype.val h))
  have hmk : AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion Hk.1 :=
    isOpenImmersion_homOfPullbackEq_of_injective _
      (AnalyticMap.isLocalDiffeomorph_restrictMap hoe.1 (W k) V₀ hleV) hinj _
  exact Hom.ext ((cancel_mono Hk.1).mp (congrArg Subtype.val
    (CategoryTheory.comp_eq_of_over_ambient (𝒞 := KLocallyRingedSpace.{u} 𝕜) e_inv ofR mapk Hk
      (D.resIn bed W hW hbed k) mapstar hsq _ hφ map₀ Hw hcm Hf hHw)))

private theorem isAnalyticOpenEmbedding_comp {n : ℕ}
    {M₁ M₂ M₃ : AnalyticManifold.{u} 𝕜 (Fin n → 𝕜)}
    {f : AnalyticMap M₁ M₂} {g : AnalyticMap M₂ M₃}
    (hg : IsAnalyticOpenEmbedding g) (hf : IsAnalyticOpenEmbedding f) :
    IsAnalyticOpenEmbedding (g.comp f) :=
  ⟨AnalyticManifold.BlowUpSequence.isLocalDiffeomorph_comp hg.1 hf.1, hg.2.comp hf.2⟩

private theorem exists_iso_resIn_localResolutionHomOn {U : Set X}
    (D : LocalEmbeddingData 𝕜 X U) (bed : BEDanFamStar.{u} 𝕜) (hbed : bed.IsEmbeddedDesing)
    (W : ∀ k : D.ι, Opens (pieceAmbient.{u} 𝕜 (D.embedding k).G))
    (hW : ∀ k, IsCompact (closure (W k : Set (pieceAmbient.{u} 𝕜 (D.embedding k).G))))
    (k : D.ι) (Q : Opens (pieceAmbient.{u} 𝕜 (D.embedding k).G)) (hQ : Q ≤ W k)
    {M₀ : AnalyticManifold.{u} 𝕜 (Fin D.n → 𝕜)}
    (T₀ : AnalyticTriple (ContinuousLinearEquiv.refl 𝕜 (Fin D.n → 𝕜)) M₀)
    (hT₀ : DomBEDan 𝕜 T₀) (W₀ : Opens M₀) (hW₀ : IsCompact (closure (W₀ : Set M₀)))
    (w : AnalyticMap M₀ D.sigmaAmbient) (hw : IsAnalyticOpenEmbedding w)
    (hpw : T₀.IsPullbackOf D.sigmaTriple w)
    (hwV : ⇑w '' (W₀ : Set M₀) ⊆ (D.ambImage W : Set D.sigmaAmbient))
    (himg : ⇑(sigmaMk (fun l => pieceAmbient.{u} 𝕜 (D.embedding l).G) k) '' (Q : Set _) =
      ⇑w '' (W₀ : Set M₀)) :
    ∃ e : ((D.embedding k).localResolution bed (W k) (hW k)).toKLocallyRingedSpace.restrictOpen
        (Opens.comap ⟨KLocallyRingedSpace.Hom.toFun (D.pieceToSpace bed k (W k) (hW k)),
          Hom.continuous_toFun _⟩ ((D.embedding k).domOpens Q)) ≅
      (bed.localResolutionOn T₀ hT₀ W₀ hW₀).toKLocallyRingedSpace,
      e.hom ≫ bed.localResolutionHomOn D.sigmaTriple D.domBEDan_sigmaTriple (D.ambImage W)
          (D.isCompact_closure_ambImage W hW) T₀ hT₀ w hw hpw W₀ hW₀ hwV hbed =
        ofRestrict _ _ ≫ D.resIn bed W hW hbed k ∧
      e.inv ≫ ofRestrict _ _ ≫ D.resIn bed W hW hbed k =
        bed.localResolutionHomOn D.sigmaTriple D.domBEDan_sigmaTriple (D.ambImage W)
          (D.isCompact_closure_ambImage W hW) T₀ hT₀ w hw hpw W₀ hW₀ hwV hbed := by
  have h1 : AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion
      (ofRestrict ((D.embedding k).localResolution bed (W k) (hW k)).toKLocallyRingedSpace
          (Opens.comap ⟨KLocallyRingedSpace.Hom.toFun (D.pieceToSpace bed k (W k) (hW k)),
            Hom.continuous_toFun _⟩ ((D.embedding k).domOpens Q)) ≫
        D.resIn bed W hW hbed k).1 :=
    @AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.comp _ _ _ _ inferInstance _
      (D.isOpenImmersion_resIn bed W hW hbed k)
  have h2 : AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion
      (bed.localResolutionHomOn D.sigmaTriple D.domBEDan_sigmaTriple (D.ambImage W)
        (D.isCompact_closure_ambImage W hW) T₀ hT₀ w hw hpw W₀ hW₀ hwV hbed).1 :=
    bed.isOpenImmersion_localResolutionHomOn _ _ _ _ T₀ hT₀ w hw hpw W₀ hW₀ hwV hbed
  have hr := range_ofRestrict_resIn_eq_range_localResolutionHomOn D bed hbed W hW k Q hQ T₀ hT₀
    W₀ hW₀ w hw hpw hwV himg
  exact ⟨@isoOfRangeEq _ _ _ _ _ _ _ h1 h2 hr,
    isoOfRangeEq_hom_comp _ _ hr, Glue.isoOfRangeEq_inv_comp _ _ hr⟩

end Helpers

section Mixed

variable {U₁ U₂ : Set X} (D₁ : LocalEmbeddingData 𝕜 X U₁) (D₂ : LocalEmbeddingData 𝕜 X U₂)
  (bed : BEDanFamStar.{u} 𝕜) (hbed : bed.IsEmbeddedDesing)
  (W₁ : ∀ i : D₁.ι, Opens (pieceAmbient.{u} 𝕜 ((D₁.padLeftData D₂.n).embedding i).G))
  (hW₁ : ∀ i, IsCompact (closure (W₁ i : Set (pieceAmbient.{u} 𝕜
    ((D₁.padLeftData D₂.n).embedding i).G))))
  (W₂ : ∀ j : D₂.ι, Opens (pieceAmbient.{u} 𝕜 ((D₂.padRightData D₁.n).embedding j).G))
  (hW₂ : ∀ j, IsCompact (closure (W₂ j : Set (pieceAmbient.{u} 𝕜
    ((D₂.padRightData D₁.n).embedding j).G))))

private theorem exists_mixedTransition_of_shear (i : D₁.ι) (j : D₂.ι)
    (O' : Opens X) (hO'₁ : (O' : Set X) ⊆ D₁.piece i) (hO'₂ : (O' : Set X) ⊆ D₂.piece j)
    (W₁' : Opens ((D₁.embedding i).padRestrictAmbient O'.isOpen hO'₁ (Fin.castAddEmb D₂.n)))
    (W₂' : Opens ((D₂.embedding j).padRestrictAmbient O'.isOpen hO'₂ (Fin.natAddEmb D₁.n)))
    (g : AnalyticMap
      (((D₁.embedding i).padRestrictAmbient O'.isOpen hO'₁ (Fin.castAddEmb D₂.n)).restrict W₁')
      (((D₂.embedding j).padRestrictAmbient O'.isOpen hO'₂ (Fin.natAddEmb D₁.n)).restrict W₂'))
    (hloc : IsLocalDiffeomorph 𝓘(𝕜, Fin (D₁.n + D₂.n) → 𝕜)
      𝓘(𝕜, Fin (D₁.n + D₂.n) → 𝕜) ω g)
    (hbij : Function.Bijective g)
    (hI : (((D₁.embedding i).restrictPiece O'.isOpen hO'₁).padAlong
          (Fin.castAddEmb D₂.n)).ideal.restrict W₁' =
        ((((D₂.embedding j).restrictPiece O'.isOpen hO'₂).padAlong
          (Fin.natAddEmb D₁.n)).ideal.restrict W₂').pullback ⇑g g.contMDiff)
    (hmor : (IdealSheaf.homOfPullbackEq ⇑g g.contMDiff hI ≫
          (((D₂.embedding j).restrictPiece O'.isOpen hO'₂).padAlong
            (Fin.natAddEmb D₁.n)).restrictedIdealHom W₂') ≫
          (((D₂.embedding j).restrictPiece O'.isOpen hO'₂).padAlong
            (Fin.natAddEmb D₁.n)).embInv =
        (((D₁.embedding i).restrictPiece O'.isOpen hO'₁).padAlong
          (Fin.castAddEmb D₂.n)).restrictedIdealHom W₁' ≫
        (((D₁.embedding i).restrictPiece O'.isOpen hO'₁).padAlong
          (Fin.castAddEmb D₂.n)).embInv)
    (W₀ : Opens (((D₁.embedding i).padRestrictAmbient O'.isOpen hO'₁
      (Fin.castAddEmb D₂.n)).restrict W₁'))
    (hW₀ : IsCompact (closure W₀.carrier))
    (hle₁ : ⇑(((D₁.embedding i).padRestrictIncl O'.isOpen hO'₁ (Fin.castAddEmb D₂.n)).comp
        (AnalyticManifold.inclusion _ W₁')) '' W₀.carrier ⊆ (W₁ i).carrier)
    (hle₂ : ⇑(((D₂.embedding j).padRestrictIncl O'.isOpen hO'₂ (Fin.natAddEmb D₁.n)).comp
        ((AnalyticManifold.inclusion _ W₂').comp g)) '' W₀.carrier ⊆ (W₂ j).carrier)
    (Q₁ : Opens (pieceAmbient.{u} 𝕜 (((D₁.embedding i).padAlong (Fin.castAddEmb D₂.n)).G)))
    (Q₂ : Opens (pieceAmbient.{u} 𝕜 (((D₂.embedding j).padAlong (Fin.natAddEmb D₁.n)).G)))
    (hQ₁ : Q₁ ≤ W₁ i) (hQ₂ : Q₂ ≤ W₂ j)
    (hQ₁s : Q₁.carrier = ⇑(((D₁.embedding i).padRestrictIncl O'.isOpen hO'₁
      (Fin.castAddEmb D₂.n)).comp (AnalyticManifold.inclusion _ W₁')) '' W₀.carrier)
    (hQ₂s : Q₂.carrier = ⇑(((D₂.embedding j).padRestrictIncl O'.isOpen hO'₂
      (Fin.natAddEmb D₁.n)).comp ((AnalyticManifold.inclusion _ W₂').comp g)) '' W₀.carrier)
    (hP : ((D₂.embedding j).padAlong (Fin.natAddEmb D₁.n)).domOpens Q₂ =
      ((D₁.embedding i).padAlong (Fin.castAddEmb D₂.n)).domOpens Q₁) :
    let P := ((D₁.embedding i).padAlong (Fin.castAddEmb D₂.n)).domOpens Q₁
    ∃ θ : (((sumPadData D₁ D₂).embedding (Sum.inl i)).localResolution bed (W₁ i)
            (hW₁ i)).toKLocallyRingedSpace.restrictOpen
          (Opens.comap ⟨KLocallyRingedSpace.Hom.toFun ((sumPadData D₁ D₂).pieceToSpace bed
              (Sum.inl i) (W₁ i) (hW₁ i)), Hom.continuous_toFun _⟩ P) ⟶
        (((sumPadData D₁ D₂).embedding (Sum.inr j)).localResolution bed (W₂ j)
            (hW₂ j)).toKLocallyRingedSpace.restrictOpen
          (Opens.comap ⟨KLocallyRingedSpace.Hom.toFun ((sumPadData D₁ D₂).pieceToSpace bed
              (Sum.inr j) (W₂ j) (hW₂ j)), Hom.continuous_toFun _⟩ P),
      IsIso θ ∧
      ofRestrict _ _ ≫ (sumPadData D₁ D₂).pieceToSpace bed (Sum.inl i) (W₁ i) (hW₁ i) =
        (θ ≫ ofRestrict _ _) ≫ (sumPadData D₁ D₂).pieceToSpace bed (Sum.inr j) (W₂ j) (hW₂ j) ∧
      ∀ σ : (sumPadData D₁ D₂).sigmaIndex bed (sumPadOpens D₁ D₂ W₁ W₂)
          (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂),
        QuotientSpace.comap θ.1
            (QuotientSpace.comap (ofRestrict (((sumPadData D₁ D₂).embedding
                (Sum.inr j)).localResolution bed (W₂ j) (hW₂ j)).toKLocallyRingedSpace
                (Opens.comap ⟨KLocallyRingedSpace.Hom.toFun ((sumPadData D₁ D₂).pieceToSpace bed
                    (Sum.inr j) (W₂ j) (hW₂ j)), Hom.continuous_toFun _⟩ P)).1
              (QuotientSpace.comap ((sumPadData D₁ D₂).resIn bed (sumPadOpens D₁ D₂ W₁ W₂)
                  (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂) hbed (Sum.inr j)).1
                ((sumPadData D₁ D₂).sigmaMembers bed (sumPadOpens D₁ D₂ W₁ W₂)
                  (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂) hbed σ))) =
          QuotientSpace.comap (ofRestrict (((sumPadData D₁ D₂).embedding
              (Sum.inl i)).localResolution bed (W₁ i) (hW₁ i)).toKLocallyRingedSpace
              (Opens.comap ⟨KLocallyRingedSpace.Hom.toFun ((sumPadData D₁ D₂).pieceToSpace bed
                  (Sum.inl i) (W₁ i) (hW₁ i)), Hom.continuous_toFun _⟩ P)).1
            (QuotientSpace.comap ((sumPadData D₁ D₂).resIn bed (sumPadOpens D₁ D₂ W₁ W₂)
                (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂) hbed (Sum.inl i)).1
              ((sumPadData D₁ D₂).sigmaMembers bed (sumPadOpens D₁ D₂ W₁ W₂)
                (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂) hbed σ)) := by
  intro P
  let E₁ := D₁.embedding i
  let E₂ := D₂.embedding j
  let σ₁ : Fin D₁.n ↪ Fin (D₁.n + D₂.n) := Fin.castAddEmb D₂.n
  let σ₂ : Fin D₂.n ↪ Fin (D₁.n + D₂.n) := Fin.natAddEmb D₁.n
  let f₁ := (E₁.padRestrictIncl O'.isOpen hO'₁ σ₁).comp (AnalyticManifold.inclusion _ W₁')
  let f₂ := (E₂.padRestrictIncl O'.isOpen hO'₂ σ₂).comp ((AnalyticManifold.inclusion _ W₂').comp g)
  let m₁ := sigmaMk (fun k => pieceAmbient.{u} 𝕜 ((sumPadData D₁ D₂).embedding k).G) (Sum.inl i)
  let m₂ := sigmaMk (fun k => pieceAmbient.{u} 𝕜 ((sumPadData D₁ D₂).embedding k).G) (Sum.inr j)
  let u := m₁.comp f₁
  let v := m₂.comp f₂
  have hu : IsAnalyticOpenEmbedding u :=
    isAnalyticOpenEmbedding_comp (isAnalyticOpenEmbedding_sigmaMk _ (Sum.inl i))
      (isAnalyticOpenEmbedding_comp
        (isAnalyticOpenEmbedding_pieceAmbientIncl
          (padOpens_mono σ₁ (E₁.restrictAmbient_le O'.isOpen)))
        ⟨isLocalDiffeomorph_inclusion _ W₁', Subtype.val_injective⟩)
  have hv : IsAnalyticOpenEmbedding v :=
    isAnalyticOpenEmbedding_comp (isAnalyticOpenEmbedding_sigmaMk _ (Sum.inr j))
      (isAnalyticOpenEmbedding_comp
        (isAnalyticOpenEmbedding_pieceAmbientIncl
          (padOpens_mono σ₂ (E₂.restrictAmbient_le O'.isOpen)))
        (isAnalyticOpenEmbedding_comp ⟨isLocalDiffeomorph_inclusion _ W₂', Subtype.val_injective⟩
          ⟨hloc, hbij.1⟩))
  let T₀ := E₁.shearInput O'.isOpen hO'₁ σ₁ W₁'
  have hT₀ : DomBEDan 𝕜 T₀ :=
    ((E₁.restrictPiece O'.isOpen hO'₁).padAlong σ₁).domBEDan_ambientTriple_pullback_inclusion W₁'
  have hpf₁ : T₀.IsPullbackOf (E₁.padAlong σ₁).ambientTriple f₁ :=
    isPullbackOf_shearInput_padAlong E₁ O'.isOpen hO'₁ σ₁ W₁'
  have hpf₂ : T₀.IsPullbackOf (E₂.padAlong σ₂).ambientTriple f₂ :=
    isPullbackOf_shearInput_shear E₁ E₂ O'.isOpen hO'₁ hO'₂ σ₁ σ₂ W₁' W₂' g hI
  have hpu : T₀.IsPullbackOf (sumPadData D₁ D₂).sigmaTriple u :=
    ((sumPadData D₁ D₂).isPullbackOf_ambientTriple_sigmaTriple (Sum.inl i)).comp hpf₁
  have hpv : T₀.IsPullbackOf (sumPadData D₁ D₂).sigmaTriple v :=
    ((sumPadData D₁ D₂).isPullbackOf_ambientTriple_sigmaTriple (Sum.inr j)).comp hpf₂
  let V₀ := (sumPadData D₁ D₂).ambImage (sumPadOpens D₁ D₂ W₁ W₂)
  have hV₀ := (sumPadData D₁ D₂).isCompact_closure_ambImage _
    (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂)
  have huV : ⇑u '' (W₀ : Set _) ⊆ (V₀ : Set _) := by
    rintro _ ⟨q, hq, rfl⟩
    exact (sumPadData D₁ D₂).image_subset_ambImage (sumPadOpens D₁ D₂ W₁ W₂) (Sum.inl i)
      ⟨f₁ q, hle₁ ⟨q, hq, rfl⟩, rfl⟩
  have hvV : ⇑v '' (W₀ : Set _) ⊆ (V₀ : Set _) := by
    rintro _ ⟨q, hq, rfl⟩
    exact (sumPadData D₁ D₂).image_subset_ambImage (sumPadOpens D₁ D₂ W₁ W₂) (Sum.inr j)
      ⟨f₂ q, hle₂ ⟨q, hq, rfl⟩, rfl⟩
  let φu := bed.localResolutionHomOn (sumPadData D₁ D₂).sigmaTriple
    (sumPadData D₁ D₂).domBEDan_sigmaTriple V₀ hV₀ T₀ hT₀ u hu hpu W₀ hW₀ huV hbed
  let φv := bed.localResolutionHomOn (sumPadData D₁ D₂).sigmaTriple
    (sumPadData D₁ D₂).domBEDan_sigmaTriple V₀ hV₀ T₀ hT₀ v hv hpv W₀ hW₀ hvV hbed
  have hmem := fun σ => bed.comap_localResolutionHomOn_runMembers_eq_of_isPullbackOf
    (sumPadData D₁ D₂).sigmaTriple (sumPadData D₁ D₂).domBEDan_sigmaTriple hbed V₀ hV₀ T₀ hT₀
    u v hu hv hpu hpv W₀ hW₀ huV hvV σ
  let Yi := ((sumPadData D₁ D₂).embedding (Sum.inl i)).localResolution bed (W₁ i) (hW₁ i)
  let Yj := ((sumPadData D₁ D₂).embedding (Sum.inr j)).localResolution bed (W₂ j) (hW₂ j)
  let πi := (sumPadData D₁ D₂).pieceToSpace bed (Sum.inl i) (W₁ i) (hW₁ i)
  let πj := (sumPadData D₁ D₂).pieceToSpace bed (Sum.inr j) (W₂ j) (hW₂ j)
  let Oi : Opens Yi.toKLocallyRingedSpace :=
    Opens.comap ⟨KLocallyRingedSpace.Hom.toFun πi, Hom.continuous_toFun _⟩ P
  let Oj : Opens Yj.toKLocallyRingedSpace :=
    Opens.comap ⟨KLocallyRingedSpace.Hom.toFun πj, Hom.continuous_toFun _⟩ P
  let Oj' : Opens Yj.toKLocallyRingedSpace :=
    Opens.comap ⟨KLocallyRingedSpace.Hom.toFun πj, Hom.continuous_toFun _⟩
      ((E₂.padAlong σ₂).domOpens Q₂)
  let ofRi := ofRestrict Yi.toKLocallyRingedSpace Oi
  let ofRj := ofRestrict Yj.toKLocallyRingedSpace Oj
  let ofRj' := ofRestrict Yj.toKLocallyRingedSpace Oj'
  let resi := (sumPadData D₁ D₂).resIn bed (sumPadOpens D₁ D₂ W₁ W₂)
    (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂) hbed (Sum.inl i)
  let resj := (sumPadData D₁ D₂).resIn bed (sumPadOpens D₁ D₂ W₁ W₂)
    (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂) hbed (Sum.inr j)
  obtain ⟨e₁, k₂, hφ₁⟩ := exists_iso_resIn_localResolutionHomOn (sumPadData D₁ D₂) bed hbed
    (sumPadOpens D₁ D₂ W₁ W₂) (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂) (Sum.inl i)
    Q₁ hQ₁ T₀ hT₀ W₀ hW₀ u hu hpu huV ((congrArg (⇑m₁ '' ·) hQ₁s).trans (Set.image_image _ _ _))
  obtain ⟨e₂, -, hφ₂⟩ := exists_iso_resIn_localResolutionHomOn (sumPadData D₁ D₂) bed hbed
    (sumPadOpens D₁ D₂ W₁ W₂) (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂) (Sum.inr j)
    Q₂ hQ₂ T₀ hT₀ W₀ hW₀ v hv hpv hvV ((congrArg (⇑m₂ '' ·) hQ₂s).trans (Set.image_image _ _ _))
  have hset : ((Oj' : Opens Yj.toKLocallyRingedSpace) : Set Yj.toKLocallyRingedSpace) =
      (Oj : Set Yj.toKLocallyRingedSpace) :=
    congrArg (fun O : Opens X => ((Opens.comap ⟨KLocallyRingedSpace.Hom.toFun πj,
      Hom.continuous_toFun _⟩ O : Opens Yj.toKLocallyRingedSpace) :
        Set Yj.toKLocallyRingedSpace)) hP
  let ρ := restrictOpenIsoOfSetEq hset
  let θ : Yi.toKLocallyRingedSpace.restrictOpen Oi ⟶ Yj.toKLocallyRingedSpace.restrictOpen Oj :=
    e₁.hom ≫ e₂.inv ≫ ρ.hom
  have k₁ : θ ≫ ofRj ≫ resj = e₁.hom ≫ φv :=
    CategoryTheory.comp_ofRestrict_eq_of_inv_comp (𝒞 := KLocallyRingedSpace.{u} 𝕜) e₁.hom e₂.inv
      ρ.hom ofRj ofRj' (restrictOpenIsoOfSetEq_hom_comp hset) resj φv hφ₂
  refine ⟨θ, ?_, ?_, ?_⟩
  · exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _)
      (@IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_inv _) (Iso.isIso_hom _))
  · have hA₁ := comp_localResolutionMap_eq_of_over_sigma (sumPadData D₁ D₂) bed hbed
      (sumPadOpens D₁ D₂ W₁ W₂) (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂) (Sum.inl i)
      T₀ hT₀ W₀ hW₀ f₁ hle₁ hpf₁ hu hpu huV e₁.inv ofRi hφ₁
    have hA₂ := comp_localResolutionMap_eq_of_over_sigma (sumPadData D₁ D₂) bed hbed
      (sumPadOpens D₁ D₂ W₁ W₂) (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂) (Sum.inr j)
      T₀ hT₀ W₀ hW₀ f₂ hle₂ hpf₂ hv hpv hvV e₂.inv ofRj' hφ₂
    have hX₀ := homOfPullbackEq_restrictMap_comp_pieceOverHom_eq_of_shear E₁ E₂ O'.isOpen hO'₁
      hO'₂ σ₁ σ₂ W₁' W₂' g W₀ (W₁ i) (W₂ j) hle₁ hle₂ hI hmor
    exact CategoryTheory.transition_over_eq_of_parts (𝒞 := KLocallyRingedSpace.{u} 𝕜) e₁.hom e₁.inv
      e₁.hom_inv_id e₂.inv ρ.hom ofRj ofRj' (restrictOpenIsoOfSetEq_hom_comp hset) ofRi
      (((sumPadData D₁ D₂).embedding (Sum.inl i)).localResolutionMap bed (W₁ i) (hW₁ i))
      ((E₁.padAlong σ₁).pieceOverHom (W₁ i)) πi
      (((sumPadData D₁ D₂).embedding (Sum.inl i)).toSpaceMap_eq_comp_pieceOverHom bed (W₁ i)
        (hW₁ i))
      (((sumPadData D₁ D₂).embedding (Sum.inr j)).localResolutionMap bed (W₂ j) (hW₂ j))
      ((E₂.padAlong σ₂).pieceOverHom (W₂ j)) πj
      (((sumPadData D₁ D₂).embedding (Sum.inr j)).toSpaceMap_eq_comp_pieceOverHom bed (W₂ j)
        (hW₂ j))
      (bed.localResolutionMapOn T₀ hT₀ W₀ hW₀) _ _ hA₁ hA₂ hX₀
  · intro σ
    exact (congrArg (QuotientSpace.comap θ.1) (QuotientSpace.comap_comp _ _ _).symm).trans
      (comap_transition_sigmaMembers θ ofRi resi (ofRj ≫ resj) e₁.hom φu φv k₁ k₂ _ (hmem σ))

/-- **The mixed-pair transition of the common datum** ((37.2) in [Kol07, Proposition 37, proof];
[Kol07, Lemma 39] for the shear): at a point of the domains of a piece of the first level and a
piece of the second, an open `P` and an isomorphism over `X` between the parts over `P` of the two
padded pieces' local resolutions under which the common run's member of EVERY label on the second
piece pulls back to its member of the SAME label on the first. -/
theorem exists_mixedTransition_sumPadData (i : D₁.ι) (j : D₂.ι) (x : X)
    (hxi : x ∈ (sumPadData D₁ D₂).pieceDom (Sum.inl i) (W₁ i))
    (hxj : x ∈ (sumPadData D₁ D₂).pieceDom (Sum.inr j) (W₂ j)) :
    ∃ P : Opens X, x ∈ P ∧ P ≤ (sumPadData D₁ D₂).pieceDom (Sum.inl i) (W₁ i) ∧
      P ≤ (sumPadData D₁ D₂).pieceDom (Sum.inr j) (W₂ j) ∧
      ∃ θ : (((sumPadData D₁ D₂).embedding (Sum.inl i)).localResolution bed (W₁ i)
              (hW₁ i)).toKLocallyRingedSpace.restrictOpen
            (Opens.comap ⟨KLocallyRingedSpace.Hom.toFun ((sumPadData D₁ D₂).pieceToSpace bed
                (Sum.inl i) (W₁ i)
              (hW₁ i)), Hom.continuous_toFun _⟩ P) ⟶
          (((sumPadData D₁ D₂).embedding (Sum.inr j)).localResolution bed (W₂ j)
              (hW₂ j)).toKLocallyRingedSpace.restrictOpen
            (Opens.comap ⟨KLocallyRingedSpace.Hom.toFun ((sumPadData D₁ D₂).pieceToSpace bed
                (Sum.inr j) (W₂ j)
              (hW₂ j)), Hom.continuous_toFun _⟩ P),
        IsIso θ ∧
        ofRestrict _ _ ≫ (sumPadData D₁ D₂).pieceToSpace bed (Sum.inl i) (W₁ i) (hW₁ i) =
          (θ ≫ ofRestrict _ _) ≫ (sumPadData D₁ D₂).pieceToSpace bed (Sum.inr j) (W₂ j) (hW₂ j) ∧
        ∀ σ : (sumPadData D₁ D₂).sigmaIndex bed (sumPadOpens D₁ D₂ W₁ W₂)
            (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂),
          QuotientSpace.comap θ.1
              (QuotientSpace.comap (ofRestrict (((sumPadData D₁ D₂).embedding
                  (Sum.inr j)).localResolution bed (W₂ j) (hW₂ j)).toKLocallyRingedSpace
                  (Opens.comap ⟨KLocallyRingedSpace.Hom.toFun ((sumPadData D₁ D₂).pieceToSpace bed
                      (Sum.inr j) (W₂ j)
                    (hW₂ j)), Hom.continuous_toFun _⟩ P)).1
                (QuotientSpace.comap ((sumPadData D₁ D₂).resIn bed (sumPadOpens D₁ D₂ W₁ W₂)
                    (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂) hbed (Sum.inr j)).1
                  ((sumPadData D₁ D₂).sigmaMembers bed (sumPadOpens D₁ D₂ W₁ W₂)
                    (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂) hbed σ))) =
            QuotientSpace.comap (ofRestrict (((sumPadData D₁ D₂).embedding
                (Sum.inl i)).localResolution bed (W₁ i) (hW₁ i)).toKLocallyRingedSpace
                (Opens.comap ⟨KLocallyRingedSpace.Hom.toFun ((sumPadData D₁ D₂).pieceToSpace bed
                    (Sum.inl i) (W₁ i)
                  (hW₁ i)), Hom.continuous_toFun _⟩ P)).1
              (QuotientSpace.comap ((sumPadData D₁ D₂).resIn bed (sumPadOpens D₁ D₂ W₁ W₂)
                  (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂) hbed (Sum.inl i)).1
                ((sumPadData D₁ D₂).sigmaMembers bed (sumPadOpens D₁ D₂ W₁ W₂)
                  (isCompact_closure_sumPadOpens D₁ D₂ W₁ W₂ hW₁ hW₂) hbed σ)) := by
  let O' : Opens X := (sumPadData D₁ D₂).pieceDom (Sum.inl i) (W₁ i) ⊓
    (sumPadData D₁ D₂).pieceDom (Sum.inr j) (W₂ j)
  have hO' : IsOpen (O' : Set X) := O'.isOpen
  have hxO' : x ∈ (O' : Set X) := Opens.mem_inf.mpr ⟨hxi, hxj⟩
  have hO'₁ : (O' : Set X) ⊆ D₁.piece i := fun z hz =>
    ((sumPadData D₁ D₂).embedding (Sum.inl i)).domOpens_subset
      ((sumPadData D₁ D₂).isOpen_piece (Sum.inl i)) (W₁ i) (Opens.mem_inf.mp hz).1
  have hO'₂ : (O' : Set X) ⊆ D₂.piece j := fun z hz =>
    ((sumPadData D₁ D₂).embedding (Sum.inr j)).domOpens_subset
      ((sumPadData D₁ D₂).isOpen_piece (Sum.inr j)) (W₂ j) (Opens.mem_inf.mp hz).2
  let E₁ := D₁.embedding i
  let E₂ := D₂.embedding j
  let σ₁ : Fin D₁.n ↪ Fin (D₁.n + D₂.n) := Fin.castAddEmb D₂.n
  let σ₂ : Fin D₂.n ↪ Fin (D₁.n + D₂.n) := Fin.natAddEmb D₁.n
  let x' : X.restrictSet (O' : Set X) := ⟨x, (mem_openOf_iff_of_isOpen X hO' x).mpr hxO'⟩
  obtain ⟨W₁', W₂', g, hxW₁, hloc, hbij, ⟨hI, hmor⟩, hpt⟩ :=
    exists_padded_equivalence_hom_point (E₁.restrictPiece hO' hO'₁) (E₂.restrictPiece hO' hO'₂) x'
  let Sp := (E₁.restrictPiece hO' hO'₁).padAlong σ₁
  let Tp := (E₂.restrictPiece hO' hO'₂).padAlong σ₂
  let ι₁ := AnalyticManifold.inclusion (E₁.padRestrictAmbient hO' hO'₁ σ₁) W₁'
  let ι₂ := AnalyticManifold.inclusion (E₂.padRestrictAmbient hO' hO'₂ σ₂) W₂'
  let g' : AnalyticMap ((E₁.padRestrictAmbient hO' hO'₁ σ₁).restrict W₁')
      ((E₂.padRestrictAmbient hO' hO'₂ σ₂).restrict W₂') := g
  let a₁ := E₁.padRestrictIncl hO' hO'₁ σ₁
  let a₂ := E₂.padRestrictIncl hO' hO'₂ σ₂
  have hxV₁ : x ∈ openOf X (D₁.piece i) :=
    (mem_openOf_iff_of_isOpen X (D₁.isOpen_piece i) x).mpr (hO'₁ hxO')
  have hxV₂ : x ∈ openOf X (D₂.piece j) :=
    (mem_openOf_iff_of_isOpen X (D₂.isOpen_piece j) x).mpr (hO'₂ hxO')
  let y₁ : X.restrictSet (D₁.piece i) := ⟨x, hxV₁⟩
  let y₂ : X.restrictSet (D₂.piece j) := ⟨x, hxV₂⟩
  let p₀ : (E₁.padRestrictAmbient hO' hO'₁ σ₁).restrict W₁' := ⟨Sp.ambientPoint x', hxW₁⟩
  have hamb₁ : a₁ (ι₁ p₀) = (E₁.padAlong σ₁).ambientPoint y₁ :=
    (congrArg (pieceAmbientIncl (padOpens_mono σ₁ (E₁.restrictAmbient_le hO')))
      ((E₁.restrictPiece hO' hO'₁).ambientPoint_padAlong σ₁ x')).trans
      ((pieceAmbientIncl_padExt σ₁ (E₁.restrictAmbient_le hO') _).trans
        ((congrArg (padExt σ₁ E₁.G)
          (E₁.pieceAmbientIncl_ambientPoint_restrictPiece hO' hO'₁ x')).trans
          (E₁.ambientPoint_padAlong σ₁ _).symm))
  have hamb₂ : a₂ (ι₂ (g' p₀)) = (E₂.padAlong σ₂).ambientPoint y₂ :=
    (congrArg (pieceAmbientIncl (padOpens_mono σ₂ (E₂.restrictAmbient_le hO')))
      (hpt x' hxW₁)).trans
      ((congrArg (pieceAmbientIncl (padOpens_mono σ₂ (E₂.restrictAmbient_le hO')))
        ((E₂.restrictPiece hO' hO'₂).ambientPoint_padAlong σ₂ x')).trans
        ((pieceAmbientIncl_padExt σ₂ (E₂.restrictAmbient_le hO') _).trans
          ((congrArg (padExt σ₂ E₂.G)
            (E₂.pieceAmbientIncl_ambientPoint_restrictPiece hO' hO'₂ x')).trans
            (E₂.ambientPoint_padAlong σ₂ _).symm)))
  have hx₁ : (E₁.padAlong σ₁).ambientPoint y₁ ∈ W₁ i :=
    ((sumPadData D₁ D₂).embedding (Sum.inl i)).mem_embPreimage_of_val_mem_domOpens (W₁ i) y₁ hxi
  have hx₂ : (E₂.padAlong σ₂).ambientPoint y₂ ∈ W₂ j :=
    ((sumPadData D₁ D₂).embedding (Sum.inr j)).mem_embPreimage_of_val_mem_domOpens (W₂ j) y₂ hxj
  let Wi : Opens (pieceAmbient.{u} 𝕜 (E₁.padAlong σ₁).G) := W₁ i
  let Wj : Opens (pieceAmbient.{u} 𝕜 (E₂.padAlong σ₂).G) := W₂ j
  let A₁ : Opens ((E₁.padRestrictAmbient hO' hO'₁ σ₁).restrict W₁') :=
    preimageOpens (a₁.comp ι₁) (a₁.comp ι₁).contMDiff Wi
  let A₂ : Opens ((E₁.padRestrictAmbient hO' hO'₁ σ₁).restrict W₁') :=
    preimageOpens (a₂.comp (ι₂.comp g')) (a₂.comp (ι₂.comp g')).contMDiff Wj
  have hp₀ : p₀ ∈ A₁ ⊓ A₂ :=
    Opens.mem_inf.mpr ⟨show (a₁.comp ι₁) p₀ ∈ Wi from Set.mem_of_eq_of_mem hamb₁ hx₁,
      show (a₂.comp (ι₂.comp g')) p₀ ∈ Wj from Set.mem_of_eq_of_mem hamb₂ hx₂⟩
  have : LocallyCompactSpace ((E₁.padRestrictAmbient hO' hO'₁ σ₁).restrict W₁') :=
    locallyCompactSpace_of_finiteDimensional 𝕜 (Fin (D₁.n + D₂.n) → 𝕜) _
  obtain ⟨W₀, hp₀W₀, hW₀le, hW₀⟩ := exists_opens_isCompact_closure_mem_le _ hp₀
  have hle₁ : ⇑(a₁.comp ι₁) '' (W₀ : Set _) ⊆ (Wi : Set _) := by
    rintro _ ⟨q, hq, rfl⟩
    exact (Opens.mem_inf.mp (hW₀le hq)).1
  have hle₂ : ⇑(a₂.comp (ι₂.comp g')) '' (W₀ : Set _) ⊆ (Wj : Set _) := by
    rintro _ ⟨q, hq, rfl⟩
    exact (Opens.mem_inf.mp (hW₀le hq)).2
  let Q₁' := AnalyticMap.imageOpens ι₁ (isLocalDiffeomorph_inclusion _ W₁') W₀
  let Q₁ := pieceAmbientImageOpens (padOpens_mono σ₁ (E₁.restrictAmbient_le hO')) Q₁'
  let Q₂' := AnalyticMap.imageOpens (ι₂.comp g')
    (AnalyticManifold.BlowUpSequence.isLocalDiffeomorph_comp
      (isLocalDiffeomorph_inclusion _ W₂') hloc) W₀
  let Q₂ := pieceAmbientImageOpens (padOpens_mono σ₂ (E₂.restrictAmbient_le hO')) Q₂'
  have hQ₁ : Q₁ ≤ Wi := by
    intro w hw; obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hw; exact hle₁ ⟨q, hq, rfl⟩
  have hQ₂ : Q₂ ≤ Wj := by
    intro w hw; obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hw; exact hle₂ ⟨q, hq, rfl⟩
  have hP : (E₂.padAlong σ₂).domOpens Q₂ = (E₁.padAlong σ₁).domOpens Q₁ :=
    (E₂.domOpens_padAlong_pieceAmbientImageOpens hO' hO'₂ σ₂ Q₂').trans
      ((Sp.domOpens_imageOpens_eq_of_shear Tp W₁' W₂' g hbij hloc hI hmor hpt W₀).symm.trans
        (E₁.domOpens_padAlong_pieceAmbientImageOpens hO' hO'₁ σ₁ Q₁').symm)
  have hxP : x ∈ (E₁.padAlong σ₁).domOpens Q₁ :=
    (E₁.padAlong σ₁).mem_domOpens.mpr ⟨y₁, ⟨ι₁ p₀, ⟨p₀, hp₀W₀, rfl⟩, hamb₁⟩, rfl⟩
  have hP₁ : (E₁.padAlong σ₁).domOpens Q₁ ≤ (sumPadData D₁ D₂).pieceDom (Sum.inl i) (W₁ i) :=
    fun _ hz => by
      obtain ⟨y, hy, rfl⟩ := (E₁.padAlong σ₁).mem_domOpens.mp hz
      exact ((sumPadData D₁ D₂).embedding _).mem_domOpens.mpr ⟨y, hQ₁ hy, rfl⟩
  have hP₂ : (E₁.padAlong σ₁).domOpens Q₁ ≤ (sumPadData D₁ D₂).pieceDom (Sum.inr j) (W₂ j) :=
    fun z hz => by
      have hz' : z ∈ (E₂.padAlong σ₂).domOpens Q₂ := by rw [hP]; exact hz
      obtain ⟨y, hy, rfl⟩ := (E₂.padAlong σ₂).mem_domOpens.mp hz'
      exact ((sumPadData D₁ D₂).embedding _).mem_domOpens.mpr ⟨y, hQ₂ hy, rfl⟩
  exact ⟨(E₁.padAlong σ₁).domOpens Q₁, hxP, hP₁, hP₂,
    exists_mixedTransition_of_shear D₁ D₂ bed hbed W₁ hW₁ W₂ hW₂ i j O' hO'₁ hO'₂ W₁' W₂' g'
      hloc hbij hI hmor W₀ hW₀ hle₁ hle₂ Q₁ Q₂ hQ₁ hQ₂ (Set.image_image _ _ _)
      (Set.image_image _ _ _) hP⟩

end Mixed

end Hironaka.Manifold.LocalEmbeddingData

end
