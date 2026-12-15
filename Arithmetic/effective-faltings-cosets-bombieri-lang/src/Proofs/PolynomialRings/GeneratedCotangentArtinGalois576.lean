module
public import Proofs.ArtinGalois.ArtinGaloisNs278MvpolyPolyCard
public import Proofs.PolynomialRings.GeneratedCotangentMvpolyPoly884
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CoreArithmetic.PolynomialRingsNs10CoreArithmeticEq
import Proofs.PolynomialRings.IsHomogeneousArtinGaloisEq

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveForm
open Arithmetic2.V.EffectiveForm ArtinGaloisNs278

variable {r : ℕ} {B : Finset (Fin (r + 1))}

variable {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ}

abbrev PolynomialRingsRelationsNs.artinGaloisDef_576 (CoreArithmeticNs2082 : PolynomialRingsRelationsNs G θ ρ μ qs e z o B m₀) : ArtinGaloisNs758 :=
  ⟨CoreArithmeticNs2082.Z.K, CoreArithmeticNs2082.T, fun t => CoreArithmeticNs2082.w t, CoreArithmeticNs2082.indep⟩

variable (CoreArithmeticNs2082 : PolynomialRingsRelationsNs G θ ρ μ qs e z o B m₀)

include CoreArithmeticNs2082 in
theorem PolynomialRingsRelationsNs.polynomial_rings_ne_zero_lem_62 : z o ≠ 0 := by
  intro h0
  have h1 : CoreArithmeticNs2082.w (PolynomialRingsNs1086.artinGaloisDef_50 o) = 1 := by rw [CoreArithmeticNs2082.prop_fld_802, CoreArithmeticNs2082.polynomial_rings_ne_zero_lem_508]
  have h := CoreArithmeticNs2082.spec (X (PolynomialRingsNs1086.artinGaloisDef_50 o) - 1) (by simp [h1])
  simp [mvpolyPolyDef_98, wittSubspaceDef_616, PolynomialRingsNs1086.artinGaloisDef_50, h0] at h

include CoreArithmeticNs2082 in
theorem PolynomialRingsRelationsNs.polynomial_rings_ne_zero_lem_154 (hs : (specialise θ qs).IsHomogeneous e)
    (log_height_finrank_log_le_lem_8 : aeval z (specialise θ qs) ≠ 0) :
    aeval (fun l => z l / z o) (specialise θ qs) ≠ 0 := by
  have h := hs.artin_galois_eq_of_mvpoly_poly_lem (z o)⁻¹ z
  simp only [← div_eq_inv_mul] at h
  rw [h]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero CoreArithmeticNs2082.polynomial_rings_ne_zero_lem_62)) log_height_finrank_log_le_lem_8

theorem PolynomialRingsRelationsNs.polynomial_rings_ne_zero_lem_282 (hs : (specialise θ qs).IsHomogeneous e)
    (log_height_finrank_log_le_lem_8 : aeval z (specialise θ qs) ≠ 0) (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) :
    CoreArithmeticNs2082.w (PolynomialRingsNs1086.mvpolyPolyDef_38 b) ≠ 0 := by
  intro h0
  have h := CoreArithmeticNs2082.spec (X (PolynomialRingsNs1086.mvpolyPolyDef_38 b)) (by simp [h0])
  simp only [aeval_X, mvpolyPolyDef_98, wittSubspaceDef_616, PolynomialRingsNs1086.mvpolyPolyDef_38, div_eq_zero_iff,
    pow_eq_zero_iff', ne_eq] at h
  rcases h with h | ⟨h, -⟩
  · exact CoreArithmeticNs2082.polynomial_rings_ne_zero_lem_154 hs log_height_finrank_log_le_lem_8 h
  · exact h.elim ((hB b).mp b.2) CoreArithmeticNs2082.polynomial_rings_ne_zero_lem_62

theorem PolynomialRingsRelationsNs.polynomial_rings_prop_of_mvpoly_poly_lem_704 (h_eq_hyp_9320 : PolynomialRingsNs10.CoreArithmeticNs134 G) {g : ℕ}
    {q : MvPolynomial (Option (Fin (r + 1))) ℤ} (hq : Bounded2 g q) (hg : g ≤ G CoreArithmeticNs2082.m) :
    AlgOfSize (G^[2] CoreArithmeticNs2082.m) CoreArithmeticNs2082.artinGaloisDef_576.y (aeval CoreArithmeticNs2082.Z.ξ (specialise θ q)) := by
  have core_arithmetic_eq_lem_15176 : ∀ o' : Option (Fin (r + 1)),
      AlgOfSize (G CoreArithmeticNs2082.m) CoreArithmeticNs2082.artinGaloisDef_576.y (o'.elim (CoreArithmeticNs2082.w PolynomialRingsNs1086.matrixLinearDef_20) CoreArithmeticNs2082.Z.ξ) := by
    rintro (_ | l)
    · exact CoreArithmeticNs2082.size _
    · rw [Option.elim_some, ← CoreArithmeticNs2082.prop_fld_802]
      exact CoreArithmeticNs2082.size _
  refine (h_eq_hyp_9320.nat_deg_ne_zero_of_coeff_lem CoreArithmeticNs2082.artinGaloisDef_576 _ _).1 _ _ core_arithmetic_eq_lem_15176
    ⟨q, 1, Bounded2.mono hg hq, mvpoly_poly_eq_lem_34 _, by simp, ?_⟩
  rw [map_one, one_mul, polynomial_rings_eq_of_mvpoly_poly_lem_1264, CoreArithmeticNs2082.val_fld_3228]

theorem PolynomialRingsRelationsNs.polynomial_rings_eq_lem_3156 (hG : CoreArithmeticNs3170 G) (hr : r + 1 ≤ CoreArithmeticNs2082.m) (i : Fin CoreArithmeticNs2082.Z.n) :
    CoreArithmeticNs2082.artinGaloisDef_576.ConvexMeasureNs1988 (G CoreArithmeticNs2082.m) fun t => CoreArithmeticNs2082.Z.D i (CoreArithmeticNs2082.artinGaloisDef_576.y t) := by
  have hm : r + 1 ≤ G CoreArithmeticNs2082.m := hr.trans (hG.core_arithmetic_le_lem_36 _).le
  have hT : Fintype.card CoreArithmeticNs2082.T ≤ G CoreArithmeticNs2082.m := (Nat.le_succ_of_le CoreArithmeticNs2082.card_le_lem_374).trans hm
  refine ⟨hT, hT, fun t =>
    AlgOfSize.mono ((Nat.le_add_left 2 CoreArithmeticNs2082.m).trans (hG.witt_subspace_le_lem_236 _))
      (artin_galois_prop_lem_1976 _ ?_)⟩
  have h := CoreArithmeticNs2082.dual i (CoreArithmeticNs2082.free.symm t)
  rw [Equiv.apply_symm_apply] at h
  change CoreArithmeticNs2082.Z.D i (CoreArithmeticNs2082.w t) = 0 ∨ CoreArithmeticNs2082.Z.D i (CoreArithmeticNs2082.w t) = 1
  rw [h]
  split_ifs <;> simp

theorem PolynomialRingsRelationsNs.polynomial_rings_prop_lem_538 (hG : CoreArithmeticNs3170 G) (h_eq_hyp_9320 : PolynomialRingsNs10.CoreArithmeticNs134 G) (hr : r + 1 ≤ CoreArithmeticNs2082.m)
    (i : Fin CoreArithmeticNs2082.Z.n) (j : PolynomialRingsNs1086 r B) :
    AlgOfSize (G^[2] CoreArithmeticNs2082.m) CoreArithmeticNs2082.artinGaloisDef_576.y (CoreArithmeticNs2082.Z.D i (CoreArithmeticNs2082.w j)) :=
  h_eq_hyp_9320.tendsto_exists_lem CoreArithmeticNs2082.artinGaloisDef_576 _ (CoreArithmeticNs2082.Z.D i) _ (CoreArithmeticNs2082.polynomial_rings_eq_lem_3156 hG hr i) (CoreArithmeticNs2082.size j)

theorem PolynomialRingsRelationsNs.polynomial_rings_prop_lem_1482 (hG : CoreArithmeticNs3170 G) (h_eq_hyp_9320 : PolynomialRingsNs10.CoreArithmeticNs134 G) (hr : r + 1 ≤ CoreArithmeticNs2082.m)
    {ω : ArtinGaloisHelpersNs4 ρ} {g : ℕ} (hg : g ≤ G CoreArithmeticNs2082.m)
    (hc : ∀ a b l, ∃ q, Bounded2 g q ∧ specialise θ q = ω.c a b l) (a : Fin ω.g)
    (i : Fin CoreArithmeticNs2082.Z.n) : AlgOfSize (G^[3] CoreArithmeticNs2082.m) CoreArithmeticNs2082.artinGaloisDef_576.y (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω a i) := by
  let u : Fin (r + 1) ⊕ Fin (r + 1) → CoreArithmeticNs2082.Z.K :=
    Sum.elim (fun l => aeval CoreArithmeticNs2082.Z.ξ (ω.c a CoreArithmeticNs2082.Z.o l)) fun l => CoreArithmeticNs2082.Z.D i (CoreArithmeticNs2082.Z.ξ l)
  have hu : ∀ j, AlgOfSize (G^[2] CoreArithmeticNs2082.m) CoreArithmeticNs2082.artinGaloisDef_576.y (u j) := by
    rintro (l | l)
    · obtain ⟨q, hq, hq'⟩ := hc a CoreArithmeticNs2082.Z.o l
      simpa [u, ← hq'] using CoreArithmeticNs2082.polynomial_rings_prop_of_mvpoly_poly_lem_704 h_eq_hyp_9320 hq hg
    · simpa [u, ← CoreArithmeticNs2082.prop_fld_802] using CoreArithmeticNs2082.polynomial_rings_prop_lem_538 hG h_eq_hyp_9320 hr i (PolynomialRingsNs1086.artinGaloisDef_50 l)
  have hb : r + 1 + 2 ≤ G^[2] CoreArithmeticNs2082.m :=
    (Nat.add_le_add_right hr 2).trans
      ((hG.witt_subspace_le_lem_236 _).trans (hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl))
  refine (h_eq_hyp_9320.nat_deg_ne_zero_of_coeff_lem CoreArithmeticNs2082.artinGaloisDef_576 _ _).1 u _ hu ⟨∑ l, X (Sum.inl l) * X (Sum.inr l), 1,
    Bounded2.mono (by simpa using hb) (mvpoly_poly_card_mem_lem_4 Finset.univ _ _), mvpoly_poly_eq_lem_34 _,
    by simp, ?_⟩
  simp [u, mvpolyPolyDef_884, PolynomialRingsNs116.sum_eq_lem_32]

theorem PolynomialRingsRelationsNs.polynomial_rings_eq_lem_2504 (b : B) (j : Fin CoreArithmeticNs2082.Z.n) :
    CoreArithmeticNs2082.Z.coreArithmeticDef_1144 (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e b j =
      CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w (PolynomialRingsNs1086.mvpolyPolyDef_38 b)) / CoreArithmeticNs2082.w (PolynomialRingsNs1086.mvpolyPolyDef_38 b) := by
  have h : aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs) / CoreArithmeticNs2082.Z.ξ b ^ e = CoreArithmeticNs2082.w (PolynomialRingsNs1086.mvpolyPolyDef_38 b) := by
    rw [← CoreArithmeticNs2082.polynomial_rings_eq_lem_2260 b, mul_div_cancel_right₀ _ (pow_ne_zero _ (CoreArithmeticNs2082.polynomial_rings_ne_zero_lem_480 b))]
  simp only [PolynomialRingsNs116.coreArithmeticDef_1144, h, Pi.smul_apply, smul_eq_mul, PolynomialRingsNs116.deriv_sum_eq_lem_42]
  rw [inv_mul_eq_div]

open Classical in
theorem PolynomialRingsRelationsNs.polynomial_rings_prop_lem_670 (hG : CoreArithmeticNs3170 G) (h_eq_hyp_9320 : PolynomialRingsNs10.CoreArithmeticNs134 G) (hr : r + 1 ≤ CoreArithmeticNs2082.m)
    {ω : ArtinGaloisHelpersNs4 ρ} {g : ℕ} (hg : g ≤ G CoreArithmeticNs2082.m)
    (hc : ∀ a b l, ∃ q, Bounded2 g q ∧ specialise θ q = ω.c a b l)
    (hs : (specialise θ qs).IsHomogeneous e) (log_height_finrank_log_le_lem_8 : aeval z (specialise θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f : CoreArithmeticNs2082.Z.K}
    (hf : f ∈ CoreArithmeticNs2082.Z.coreArithmeticDef_1128 (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e b) :
    AlgOfSize (G^[4] CoreArithmeticNs2082.m) CoreArithmeticNs2082.artinGaloisDef_576.y f := by
  have hW := CoreArithmeticNs2082.polynomial_rings_prop_lem_1482 hG h_eq_hyp_9320 hr hg hc
  have hn : Fintype.card (Fin CoreArithmeticNs2082.Z.n) ≤ G^[3] CoreArithmeticNs2082.m := by
    rw [Fintype.card_fin]
    exact (Nat.le_succ_of_le CoreArithmeticNs2082.inj_le_lem_42).trans (hr.trans (hG.core_arithmetic_le_lem_262 3 _))
  have h1 : 1 ≤ G^[2] CoreArithmeticNs2082.m := le_trans (by omega) (hr.trans (hG.core_arithmetic_le_lem_262 2 _))
  have hdl : ∀ j, AlgOfSize (G^[3] CoreArithmeticNs2082.m) CoreArithmeticNs2082.artinGaloisDef_576.y
      (CoreArithmeticNs2082.Z.coreArithmeticDef_1144 (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e b j) := by
    intro j
    rw [CoreArithmeticNs2082.polynomial_rings_eq_lem_2504 b j]
    exact artin_galois_prop_lem_2760 h_eq_hyp_9320 _ h1 (CoreArithmeticNs2082.polynomial_rings_prop_lem_538 hG h_eq_hyp_9320 hr j _)
      (AlgOfSize.mono (hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl) (CoreArithmeticNs2082.size _))
      (CoreArithmeticNs2082.polynomial_rings_ne_zero_lem_282 hs log_height_finrank_log_le_lem_8 hB b)
  rw [PolynomialRingsNs116.coreArithmeticDef_1128, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hf
  rcases hf with ⟨I, -, rfl⟩ | ⟨⟨J, i₀⟩, -, rfl⟩
  · exact (h_eq_hyp_9320.nat_deg_ne_zero_of_coeff_lem _ _ (Fin CoreArithmeticNs2082.Z.n)).2 _ hn fun i j => hW _ _
  · refine (h_eq_hyp_9320.nat_deg_ne_zero_of_coeff_lem _ _ (Fin CoreArithmeticNs2082.Z.n)).2 _ hn fun i j => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · exact hdl j
    · exact hW _ _

open Classical in
theorem PolynomialRingsRelationsNs.polynomial_rings_prop_lem_244 (hG : CoreArithmeticNs3170 G) (h_eq_hyp_9320 : PolynomialRingsNs10.CoreArithmeticNs134 G) (hr : r + 1 ≤ CoreArithmeticNs2082.m)
    {ω : ArtinGaloisHelpersNs4 ρ} {g : ℕ} (hg : g ≤ G CoreArithmeticNs2082.m)
    (hc : ∀ a b l, ∃ q, Bounded2 g q ∧ specialise θ q = ω.c a b l)
    (hs : (specialise θ qs).IsHomogeneous e) (log_height_finrank_log_le_lem_8 : aeval z (specialise θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f₀ : CoreArithmeticNs2082.Z.K}
    (hf₀ : f₀ ∈ CoreArithmeticNs2082.Z.coreArithmeticDef_1128 (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e b)
    (core_arithmetic_eq_zero_lem_46 : f₀ ≠ 0) (I : Fin CoreArithmeticNs2082.Z.n → Fin ω.g) :
    AlgOfSize (G^[7] CoreArithmeticNs2082.m) CoreArithmeticNs2082.artinGaloisDef_576.y
      ((CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) I / f₀) ^ (G^[6] CoreArithmeticNs2082.m) / CoreArithmeticNs2082.w (PolynomialRingsNs1086.mvpolyPolyDef_38 b)) := by
  have h1 : 1 ≤ G^[4] CoreArithmeticNs2082.m := le_trans (by omega) (hr.trans (hG.core_arithmetic_le_lem_262 4 _))
  have hs0 := CoreArithmeticNs2082.polynomial_rings_ne_zero_lem_282 hs log_height_finrank_log_le_lem_8 hB b
  have hx : AlgOfSize (G^[5] CoreArithmeticNs2082.m) CoreArithmeticNs2082.artinGaloisDef_576.y (CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) I / f₀) :=
    artin_galois_prop_lem_2760 h_eq_hyp_9320 _ h1 (CoreArithmeticNs2082.polynomial_rings_prop_lem_670 hG h_eq_hyp_9320 hr hg hc hs log_height_finrank_log_le_lem_8 hB b
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))))
      (CoreArithmeticNs2082.polynomial_rings_prop_lem_670 hG h_eq_hyp_9320 hr hg hc hs log_height_finrank_log_le_lem_8 hB b hf₀) core_arithmetic_eq_zero_lem_46
  have h_le_hyp_344 : G^[5] CoreArithmeticNs2082.m ≤ G^[6] CoreArithmeticNs2082.m := hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
  have h_norm_lt_hyp_22 : G CoreArithmeticNs2082.m ≤ G^[6] CoreArithmeticNs2082.m := hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl
  refine (h_eq_hyp_9320.nat_deg_ne_zero_of_coeff_lem CoreArithmeticNs2082.artinGaloisDef_576 (G^[6] CoreArithmeticNs2082.m) (Fin 2)).1
    ![CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) I / f₀, CoreArithmeticNs2082.w (PolynomialRingsNs1086.mvpolyPolyDef_38 b)] _
    (fun j => by fin_cases j; exacts [AlgOfSize.mono h_le_hyp_344 hx, AlgOfSize.mono h_norm_lt_hyp_22 (CoreArithmeticNs2082.size _)])
    ⟨X 0 ^ G^[6] CoreArithmeticNs2082.m, X 1, mvpoly_poly_prop_lem_302 _ _,
      Bounded2.mono (h1.trans (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)) (mvpoly_poly_inj_le_lem_8 _),
      by simpa using hs0, ?_⟩
  simp [mul_div_cancel₀ _ hs0]

end EffectiveForm

end Corollaries.GeneratedCotangent
