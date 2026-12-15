module
public import Proofs.PolynomialRings.GeneratedCotangentArtinGalois576
public import Proofs.ArtinGalois.GeneratedCotangentPolynomialRings1220
public import Proofs.MatrixLinear.GeneratedCotangentPolynomialRingsEq
import Proofs.CoreArithmetic.PolynomialRingsNs10CoreArithmeticEq

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveForm
open Arithmetic2.V.EffectiveForm ArtinGaloisNs278

variable {r : ℕ} {B : Finset (Fin (r + 1))}

section Integral

variable {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ} (CoreArithmeticNs2082 : PolynomialRingsRelationsNs G θ ρ μ qs e z o B m₀)

private theorem artin_galois_prop_of_card_lem_94 {G : ℕ → ℕ} (hint : PolynomialRingsNs10.Integral G) (E : ArtinGaloisNs758)
    (g : ℕ) {γ κ : Type} [Fintype γ] [Fintype κ] (c : γ → E.K) (a : κ → E.K) (hc : E.ConvexMeasureNs1988 g c)
    (ha : E.ConvexMeasureNs1988 g a) (hcard : Fintype.card κ + 1 ≤ g) {n' g' : ℕ} (hn' : 0 < n')
    (D : Basis (Fin n') E.K (Derivation ℚ E.K E.K))
    (hK : ∀ x : E.K, ∃ p ∈ Algebra.adjoin (gen c) (Set.range a),
      ∃ q ∈ Algebra.adjoin (gen c) (Set.range a), x = p / q)
    (w : Fin g' → Fin n' → E.K) (s f : E.K)
    (hw : ∀ j, w j ∈ Submodule.span (Algebra.adjoin (gen c) (Set.range a))
      {y | ∃ u ∈ Algebra.adjoin (gen c) (Set.range a), y = fun i => D i u})
    (hs : s ∈ Algebra.adjoin (gen c) (Set.range a)) (hs0 : s ≠ 0) (core_arithmetic_eq_zero_lem_46 : f ≠ 0)
    (diff_det_eq_of_matrix_lem_6 : ∀ I : Fin n' → Fin g',
      (Matrix.of fun i => w (I i)).det / f ∈ Algebra.adjoin (gen c) (Set.range a))
    (h_step_hyp_16344 : ∀ (J : Fin n' → Fin g') (i₀ : Fin n'),
      (Matrix.updateRow (Matrix.of fun i => w (J i)) i₀ fun i => D i s / s).det / f ∈
        Algebra.adjoin (gen c) (Set.range a))
    (log_height_finrank_log_le_lem_8 : AlgOfSize g E.y s⁻¹)
    (hyz : ∀ I : Fin n' → Fin g', AlgOfSize g E.y ((Matrix.of fun i => w (I i)).det / f)⁻¹)
    (I₀ : Fin n' → Fin g') :
    ∃ N : ℕ, N ≤ G g ∧ ∀ I : Fin n' → Fin g',
      IsIntegral (Algebra.adjoin (gen c) (Set.range a))
        (((Matrix.of fun i => w (I i)).det / f) ^ N / s) := by
  obtain ⟨n, rfl⟩ : ∃ n, n' = n + 1 := ⟨n' - 1, by omega⟩
  refine (artin_galois_prop_of_card_lem_4 hint E g c a hc ha hcard D hK w s f hw hs hs0 core_arithmetic_eq_zero_lem_46 diff_det_eq_of_matrix_lem_6
    (fun J => ?_) log_height_finrank_log_le_lem_8 hyz).imp fun N h => ⟨h.2.1, h.2.2⟩
  convert h_step_hyp_16344 (Fin.cons (I₀ 0) J) 0 using 3
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Matrix.updateRow_apply, Fin.succ_ne_zero]

def PolynomialRingsRelationsNs.artinGaloisDef_594 : Unit → CoreArithmeticNs2082.Z.K := fun _ => CoreArithmeticNs2082.w PolynomialRingsNs1086.matrixLinearDef_20

open Classical in
def PolynomialRingsRelationsNs.artinGaloisDef_950 (ω : ArtinGaloisHelpersNs4 ρ) (b : B) (f₀ : CoreArithmeticNs2082.Z.K) :
    Fin (r + 1) ⊕ (CoreArithmeticNs2082.Z.coreArithmeticDef_1128 (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e b) →
      CoreArithmeticNs2082.Z.K :=
  Sum.elim (fun l => CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 l b)) fun f => f / f₀

theorem PolynomialRingsRelationsNs.witt_subspace_mem_lem_20 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (c : k) :
    algebraMap k CoreArithmeticNs2082.Z.K c ∈ gen CoreArithmeticNs2082.artinGaloisDef_594 := by
  have h : c ∈ IntermediateField.adjoin ℚ {θ} := hθ ▸ IntermediateField.mem_top
  have h2 : (algebraMap k CoreArithmeticNs2082.Z.K).toRatAlgHom c ∈
      (IntermediateField.adjoin ℚ {θ}).map (algebraMap k CoreArithmeticNs2082.Z.K).toRatAlgHom :=
    ⟨c, h, rfl⟩
  rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
  have hr : Set.range CoreArithmeticNs2082.artinGaloisDef_594 = {algebraMap k CoreArithmeticNs2082.Z.K θ} := by
    ext
    simp [PolynomialRingsRelationsNs.artinGaloisDef_594, CoreArithmeticNs2082.val_fld_3228, eq_comm]
  rw [gen, hr]
  simpa using h2

theorem PolynomialRingsRelationsNs.matrix_linear_eq_lem_11204 {a : CoreArithmeticNs2082.Z.K} (ha : a ∈ gen CoreArithmeticNs2082.artinGaloisDef_594) :
    ∃ c : k, algebraMap k CoreArithmeticNs2082.Z.K c = a := by
  have hle : gen CoreArithmeticNs2082.artinGaloisDef_594 ≤ (algebraMap k CoreArithmeticNs2082.Z.K).toRatAlgHom.fieldRange := by
    rw [gen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨u, rfl⟩
    exact ⟨θ, by simp [PolynomialRingsRelationsNs.artinGaloisDef_594, CoreArithmeticNs2082.val_fld_3228]⟩
  exact hle ha

theorem PolynomialRingsRelationsNs.artin_galois_le_lem_702 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (ω : ArtinGaloisHelpersNs4 ρ) (b : B)
    (f₀ : CoreArithmeticNs2082.Z.K) {x : CoreArithmeticNs2082.Z.K} (hx : x ∈ CoreArithmeticNs2082.Z.artin_galois_eq_lem_7100 b) :
    x ∈ Algebra.adjoin (gen CoreArithmeticNs2082.artinGaloisDef_594) (Set.range (CoreArithmeticNs2082.artinGaloisDef_950 ω b f₀)) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    have h : CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 l b) = CoreArithmeticNs2082.Z.ξ l / CoreArithmeticNs2082.Z.ξ b := by
      rw [eq_div_iff (CoreArithmeticNs2082.polynomial_rings_ne_zero_lem_480 b), CoreArithmeticNs2082.polynomial_rings_eq_lem_1494]
    exact Algebra.subset_adjoin ⟨Sum.inl l, by simp [PolynomialRingsRelationsNs.artinGaloisDef_950, h]⟩
  | algebraMap c =>
    exact Subalgebra.algebraMap_mem _ (⟨_, CoreArithmeticNs2082.witt_subspace_mem_lem_20 hθ c⟩ : gen CoreArithmeticNs2082.artinGaloisDef_594)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem PolynomialRingsRelationsNs.submodule_abs_exists_lem_8 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (ω : ArtinGaloisHelpersNs4 ρ)
    (b : B) (f₀ : CoreArithmeticNs2082.Z.K) {v : Fin CoreArithmeticNs2082.Z.n → CoreArithmeticNs2082.Z.K} (core_arithmetic_eq_lem_15176 : v ∈ CoreArithmeticNs2082.Z.lin_indep_eq_lem b) :
    v ∈ Submodule.span (Algebra.adjoin (gen CoreArithmeticNs2082.artinGaloisDef_594) (Set.range (CoreArithmeticNs2082.artinGaloisDef_950 ω b f₀)))
      {y | ∃ u ∈ Algebra.adjoin (gen CoreArithmeticNs2082.artinGaloisDef_594) (Set.range (CoreArithmeticNs2082.artinGaloisDef_950 ω b f₀)),
        y = fun i => CoreArithmeticNs2082.Z.D i u} := by
  induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    exact Submodule.subset_span ⟨u, CoreArithmeticNs2082.artin_galois_le_lem_702 hθ ω b f₀ hu, rfl⟩
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx =>
    exact Submodule.smul_mem _ (⟨c, CoreArithmeticNs2082.artin_galois_le_lem_702 hθ ω b f₀ c.2⟩ :
      Algebra.adjoin (gen CoreArithmeticNs2082.artinGaloisDef_594) (Set.range (CoreArithmeticNs2082.artinGaloisDef_950 ω b f₀))) hx

open Classical in
theorem PolynomialRingsRelationsNs.card_le_lem_764 (hG : CoreArithmeticNs3170 G) (hr : r + 1 ≤ CoreArithmeticNs2082.m) {ω : ArtinGaloisHelpersNs4 ρ}
    (h_le_hyp_10964 : ω.g ≤ CoreArithmeticNs2082.m) (t : CoreArithmeticNs2082.Z.K) (b : Fin (r + 1)) :
    (CoreArithmeticNs2082.Z.coreArithmeticDef_1128 (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) t e b).card ≤ G^[3] CoreArithmeticNs2082.m := by
  have hn : CoreArithmeticNs2082.Z.n ≤ CoreArithmeticNs2082.m := (Nat.le_succ_of_le CoreArithmeticNs2082.inj_le_lem_42).trans hr
  have h1 : ω.g ^ CoreArithmeticNs2082.Z.n ≤ G^[1] CoreArithmeticNs2082.m := hG.artin_galois_le_of_nat_deg_lem (i := 0) h_le_hyp_10964 hn
  have h2 : ω.g ^ CoreArithmeticNs2082.Z.n * CoreArithmeticNs2082.Z.n ≤ G^[2] CoreArithmeticNs2082.m := hG.tensor_liouville_le_lem_8 h1 (hG.up (i := 0) hn (by norm_num))
  have h3 := hG.log_le_lem_14 (hG.up h1 (by norm_num : 1 ≤ 2)) h2
  refine (Finset.card_union_le _ _).trans (le_trans ?_ h3)
  refine Nat.add_le_add (Finset.card_image_le.trans ?_) (Finset.card_image_le.trans ?_) <;> simp

theorem PolynomialRingsRelationsNs.artin_galois_prop_lem_2904 (hG : CoreArithmeticNs3170 G) (hr : r + 1 ≤ CoreArithmeticNs2082.m) :
    CoreArithmeticNs2082.artinGaloisDef_576.ConvexMeasureNs1988 (G^[5] CoreArithmeticNs2082.m) CoreArithmeticNs2082.artinGaloisDef_594 :=
  ⟨(Nat.le_succ_of_le CoreArithmeticNs2082.card_le_lem_374).trans (hr.trans (hG.core_arithmetic_le_lem_262 5 _)),
    Fintype.card_unit.trans_le (le_trans (by omega) (hr.trans (hG.core_arithmetic_le_lem_262 5 _))),
    fun _ => AlgOfSize.mono (hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl) (CoreArithmeticNs2082.size _)⟩

open Classical in
theorem PolynomialRingsRelationsNs.artin_galois_prop_lem_366 (hG : CoreArithmeticNs3170 G) (h_eq_hyp_9320 : PolynomialRingsNs10.CoreArithmeticNs134 G) (hr : r + 1 ≤ CoreArithmeticNs2082.m)
    {ω : ArtinGaloisHelpersNs4 ρ} {g : ℕ} (hg : g ≤ G CoreArithmeticNs2082.m) (h_le_hyp_10964 : ω.g ≤ CoreArithmeticNs2082.m)
    (hc : ∀ a b l, ∃ q, Bounded2 g q ∧ specialise θ q = ω.c a b l)
    (hs : (specialise θ qs).IsHomogeneous e) (log_height_finrank_log_le_lem_8 : aeval z (specialise θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f₀ : CoreArithmeticNs2082.Z.K}
    (hf₀ : f₀ ∈ CoreArithmeticNs2082.Z.coreArithmeticDef_1128 (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e b)
    (core_arithmetic_eq_zero_lem_46 : f₀ ≠ 0) :
    CoreArithmeticNs2082.artinGaloisDef_576.ConvexMeasureNs1988 (G^[5] CoreArithmeticNs2082.m) (CoreArithmeticNs2082.artinGaloisDef_950 ω b f₀) ∧
      Fintype.card (Fin (r + 1) ⊕
        (CoreArithmeticNs2082.Z.coreArithmeticDef_1128 (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e b)) + 1 ≤
        G^[5] CoreArithmeticNs2082.m := by
  have h_step_hyp_27294 : 1 ≤ G^[4] CoreArithmeticNs2082.m := le_trans (by omega) (hr.trans (hG.core_arithmetic_le_lem_262 4 _))
  have hcard : Fintype.card (Fin (r + 1) ⊕
      (CoreArithmeticNs2082.Z.coreArithmeticDef_1128 (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e b)) + 1 ≤
      G^[5] CoreArithmeticNs2082.m := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    have h3 := CoreArithmeticNs2082.card_le_lem_764 hG hr h_le_hyp_10964 (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) b
    have h4 : r + 1 + 1 ≤ G^[3] CoreArithmeticNs2082.m :=
      (Nat.add_le_add_right hr 1).trans ((by omega : CoreArithmeticNs2082.m + 1 ≤ CoreArithmeticNs2082.m + 2).trans
        ((hG.witt_subspace_le_lem_236 _).trans (hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl)))
    have h5 := hG.log_le_lem_14 h4 h3
    exact (by omega : r + 1 + _ + 1 ≤ r + 1 + 1 + _).trans
      (h5.trans (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl))
  refine ⟨⟨(Nat.le_succ_of_le CoreArithmeticNs2082.card_le_lem_374).trans (hr.trans (hG.core_arithmetic_le_lem_262 5 _)),
    (Nat.le_succ _).trans hcard, ?_⟩, hcard⟩
  rintro (l | ⟨f, hf⟩)
  · exact AlgOfSize.mono (hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl) (CoreArithmeticNs2082.size _)
  · exact artin_galois_prop_lem_2760 h_eq_hyp_9320 _ h_step_hyp_27294 (CoreArithmeticNs2082.polynomial_rings_prop_lem_670 hG h_eq_hyp_9320 hr hg hc hs log_height_finrank_log_le_lem_8 hB b hf)
      (CoreArithmeticNs2082.polynomial_rings_prop_lem_670 hG h_eq_hyp_9320 hr hg hc hs log_height_finrank_log_le_lem_8 hB b hf₀) core_arithmetic_eq_zero_lem_46

open Classical in
theorem PolynomialRingsRelationsNs.artin_galois_prop_lem_2580 (hG : CoreArithmeticNs3170 G) (h_eq_hyp_9320 : PolynomialRingsNs10.CoreArithmeticNs134 G) (hr : r + 1 ≤ CoreArithmeticNs2082.m)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) {ω : ArtinGaloisHelpersNs4 ρ} {g : ℕ} (hg : g ≤ G CoreArithmeticNs2082.m)
    (h_le_hyp_10964 : ω.g ≤ CoreArithmeticNs2082.m) (hc : ∀ a b l, ∃ q, Bounded2 g q ∧ specialise θ q = ω.c a b l)
    (hs : (specialise θ qs).IsHomogeneous e) (log_height_finrank_log_le_lem_8 : aeval z (specialise θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f₀ : CoreArithmeticNs2082.Z.K}
    (hf₀ : f₀ ∈ CoreArithmeticNs2082.Z.coreArithmeticDef_1128 (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e b)
    (core_arithmetic_eq_zero_lem_46 : f₀ ≠ 0) (I : Fin CoreArithmeticNs2082.Z.n → Fin ω.g) :
    IsIntegral (Algebra.adjoin (gen CoreArithmeticNs2082.artinGaloisDef_594) (Set.range (CoreArithmeticNs2082.artinGaloisDef_950 ω b f₀)))
      ((CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) I / f₀) ^ (G^[6] CoreArithmeticNs2082.m) / CoreArithmeticNs2082.w (PolynomialRingsNs1086.mvpolyPolyDef_38 b)) := by
  set A := Algebra.adjoin (gen CoreArithmeticNs2082.artinGaloisDef_594) (Set.range (CoreArithmeticNs2082.artinGaloisDef_950 ω b f₀))
  set s := CoreArithmeticNs2082.w (PolynomialRingsNs1086.mvpolyPolyDef_38 b)
  set t := aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)
  have hs0 : s ≠ 0 := CoreArithmeticNs2082.polynomial_rings_ne_zero_lem_282 hs log_height_finrank_log_le_lem_8 hB b
  have hsub : ∀ f ∈ CoreArithmeticNs2082.Z.coreArithmeticDef_1128 (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) t e b, f / f₀ ∈ A :=
    fun f hf => Algebra.subset_adjoin ⟨Sum.inr ⟨f, hf⟩, rfl⟩
  have h_step_hyp_22058 : ∀ I, CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) I ∈ CoreArithmeticNs2082.Z.coreArithmeticDef_1128 (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) t e b :=
    fun I => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))
  suffices h : ∃ N ≤ G^[6] CoreArithmeticNs2082.m, IsIntegral A ((CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) I / f₀) ^ N / s) by
    obtain ⟨N, hN, hint⟩ := h
    rw [show G^[6] CoreArithmeticNs2082.m = (G^[6] CoreArithmeticNs2082.m - N) + N by omega, pow_add, mul_div_assoc]
    exact ((isIntegral_algebraMap (R := A) (x := ⟨_, hsub _ (h_step_hyp_22058 I)⟩)).pow _).mul hint
  by_cases hn : CoreArithmeticNs2082.Z.n = 0
  · exact ⟨0, Nat.zero_le _, (CoreArithmeticNs2082.Z.artin_galois_eq_lem_6036 hn _).isIntegral.tower_top⟩
  have h_dvd_hyp_100 : CoreArithmeticNs2082.m ≤ G^[5] CoreArithmeticNs2082.m := hG.core_arithmetic_le_lem_262 5 _
  have h_step_hyp_27294 : 1 ≤ G^[4] CoreArithmeticNs2082.m := le_trans (by omega) (hr.trans (hG.core_arithmetic_le_lem_262 4 _))
  have hsize := fun {f} (hf : f ∈ CoreArithmeticNs2082.Z.coreArithmeticDef_1128 (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) t e b) =>
    CoreArithmeticNs2082.polynomial_rings_prop_lem_670 hG h_eq_hyp_9320 hr hg hc hs log_height_finrank_log_le_lem_8 hB b hf
  obtain ⟨h_step_hyp_36686, hcard⟩ := CoreArithmeticNs2082.artin_galois_prop_lem_366 hG h_eq_hyp_9320 hr hg h_le_hyp_10964 hc hs log_height_finrank_log_le_lem_8 hB b hf₀ core_arithmetic_eq_zero_lem_46
  have h_eq_hyp_488 := CoreArithmeticNs2082.artin_galois_prop_lem_2904 hG hr
  have hK : ∀ x : CoreArithmeticNs2082.Z.K, ∃ p ∈ A, ∃ q ∈ A, x = p / q := fun x => by
    obtain ⟨p, hp, q, hq, rfl⟩ := CoreArithmeticNs2082.Z.artin_galois_exists_lem_668 b (CoreArithmeticNs2082.polynomial_rings_ne_zero_lem_480 b) x
    exact ⟨p, CoreArithmeticNs2082.artin_galois_le_lem_702 hθ ω b f₀ hp, q, CoreArithmeticNs2082.artin_galois_le_lem_702 hθ ω b f₀ hq, rfl⟩
  have hw : ∀ j, mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω j ∈ Submodule.span A {y | ∃ u ∈ A, y = fun i => CoreArithmeticNs2082.Z.D i u} :=
    fun j => CoreArithmeticNs2082.submodule_abs_exists_lem_8 hθ ω b f₀
      ((matrix_linear_mem_lem_1874 k r ι ρ deg hρ ω CoreArithmeticNs2082.Z CoreArithmeticNs2082.eqns).1 j b (CoreArithmeticNs2082.polynomial_rings_ne_zero_lem_480 b))
  have hsA : s ∈ A := by
    have h := CoreArithmeticNs2082.Z.witt_subspace_eq_of_mvpoly_poly_lem_76 _ hs b (CoreArithmeticNs2082.polynomial_rings_ne_zero_lem_480 b)
    rw [← CoreArithmeticNs2082.polynomial_rings_eq_lem_2260 b, mul_div_cancel_right₀ _ (pow_ne_zero _ (CoreArithmeticNs2082.polynomial_rings_ne_zero_lem_480 b))] at h
    exact CoreArithmeticNs2082.artin_galois_le_lem_702 hθ ω b f₀ h.2
  have h_step_hyp_16344 : ∀ (J : Fin CoreArithmeticNs2082.Z.n → Fin ω.g) (i₀ : Fin CoreArithmeticNs2082.Z.n),
      (Matrix.updateRow (Matrix.of fun i => mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω (J i)) i₀
        fun i => CoreArithmeticNs2082.Z.D i s / s).det / f₀ ∈ A := by
    intro J i₀
    have hd : (fun i => CoreArithmeticNs2082.Z.D i s / s) = CoreArithmeticNs2082.Z.coreArithmeticDef_1144 t e b :=
      funext fun i => (CoreArithmeticNs2082.polynomial_rings_eq_lem_2504 b i).symm
    have hm : CoreArithmeticNs2082.Z.coreArithmeticDef_2838 (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) (CoreArithmeticNs2082.Z.coreArithmeticDef_1144 t e b) J i₀ ∈
        CoreArithmeticNs2082.Z.coreArithmeticDef_1128 (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) t e b :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(J, i₀), Finset.mem_univ _, rfl⟩)
    rw [hd]
    exact hsub _ hm
  have h_step_hyp_55532 : AlgOfSize (G^[5] CoreArithmeticNs2082.m) CoreArithmeticNs2082.artinGaloisDef_576.y s⁻¹ :=
    AlgOfSize.mono (hG.core_arithmetic_le_lem_2330 (i := 2) (j := 5) (by norm_num) le_rfl)
      (h_eq_hyp_9320.core_arithmetic_eq_lem_13166.core_arithmetic_eq_lem_90 (CoreArithmeticNs2082.size _))
  have hyz : ∀ I, AlgOfSize (G^[5] CoreArithmeticNs2082.m) CoreArithmeticNs2082.artinGaloisDef_576.y (CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) I / f₀)⁻¹ := by
    intro I
    rw [inv_div]
    by_cases h0 : CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) I = 0
    · rw [h0, div_zero]
      exact AlgOfSize.mono (le_trans (by omega : 2 ≤ CoreArithmeticNs2082.m + 2) ((hG.witt_subspace_le_lem_236 _).trans
        (hG.core_arithmetic_le_lem_2330 (i := 1) (j := 5) (by norm_num) le_rfl)))
        (artin_galois_prop_lem_1976 _ (Or.inl rfl))
    · exact artin_galois_prop_lem_2760 h_eq_hyp_9320 _ h_step_hyp_27294 (hsize hf₀) (hsize (h_step_hyp_22058 I)) h0
  obtain ⟨N, hN, hint⟩ := artin_galois_prop_of_card_lem_94 h_eq_hyp_9320.witt_subspace_eq_lem_48 CoreArithmeticNs2082.artinGaloisDef_576
    (G^[5] CoreArithmeticNs2082.m) CoreArithmeticNs2082.artinGaloisDef_594 (CoreArithmeticNs2082.artinGaloisDef_950 ω b f₀) h_eq_hyp_488 h_step_hyp_36686 hcard (Nat.pos_of_ne_zero hn)
    CoreArithmeticNs2082.Z.D hK (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) s f₀ hw hsA hs0 core_arithmetic_eq_zero_lem_46 (fun I => hsub _ (h_step_hyp_22058 I)) h_step_hyp_16344 h_step_hyp_55532
    hyz I
  exact ⟨N, hN, hint I⟩

end Integral

end EffectiveForm

end Corollaries.GeneratedCotangent
