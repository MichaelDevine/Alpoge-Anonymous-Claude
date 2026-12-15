module
public import Proofs.MatrixLinear.AbelianHeightsSchemesCurvesEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904

open MvPolynomial Arithmetic2.MatrixLinearNs88 Arithmetic2.AbelianHeights

variable {R K ι : Type} [CommRing R] [Field K] [Algebra R K]

def WittSubspaceNs516 (R : Type) [CommRing R] [Algebra R K] [Fintype ι] (y : ι → K) (m : ℕ) (v : (Fin m → ι) → K) : Prop :=
  ∀ b : (Fin m → ι) → R, ∑ γ, algebraMap R K (b γ) * prodDef_62 y γ = 0 → ∑ γ, algebraMap R K (b γ) * v γ = 0

abbrev IsSubmoduleLePred24 (B : Type) [CommRing B] [Algebra B K] (y : ι → K) {m : ℕ} (γ : Fin m → ι) : abs_exists_lem_108 B y m :=
  ⟨prodDef_62 y γ, matrix_linear_mem_lem_1108 B y γ⟩

theorem submodule_le_lem_130 (B : Type) [CommRing B] [Algebra B K] (y : ι → K) (m : ℕ) :
    abs_exists_lem_108 B y m ≤ Submodule.span B (Set.range (prodDef_62 (m := m) y)) := by
  induction m with
  | zero =>
    rw [abs_exists_lem_108, pow_zero, Submodule.one_eq_span]
    refine Submodule.span_mono ?_
    rintro _ rfl
    exact ⟨Fin.elim0, by simp [prodDef_62]⟩
  | succ m ih =>
    rw [abs_exists_lem_108, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.snoc β a, by simp [prodDef_62, Fin.prod_univ_castSucc]⟩

theorem sum_eq_lem_666 (B : Type) [CommRing B] [Algebra B K] [Fintype ι] (y : ι → K) (m : ℕ)
    [Module.Projective B (abs_exists_lem_108 B y m)] :
    ∃ s : abs_exists_lem_108 B y m →ₗ[B] ((Fin m → ι) → B), ∀ u, ∑ γ, s u γ • IsSubmoduleLePred24 B y γ = u := by
  let f := Fintype.linearCombination B (fun γ : Fin m → ι => IsSubmoduleLePred24 B y γ)
  have hf : Function.Surjective f := by
    rintro ⟨u, hu⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 (submodule_le_lem_130 B y m hu)
    refine ⟨c, Subtype.ext ?_⟩
    simpa [f, Fintype.linearCombination_apply] using hc
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  exact ⟨s, fun u => by simpa [f, Fintype.linearCombination_apply] using LinearMap.congr_fun hs u⟩

omit [Algebra R K] in
theorem matrix_linear_exists_of_inj_lem_6 [Algebra R K] {α : Type} [Fintype α]
    (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) (f : α → matrixLinearDef_4 K h) :
    ∃ (e : ℕ) (r : α → R), ∀ a, algebraMap R K (r a) = algebraMap R K h ^ e * f a := by
  have := schemes_curves_eq_of_irred_lem hinj hh
  obtain ⟨⟨_, e, rfl⟩, he⟩ := IsLocalization.exist_integer_multiples (Submonoid.powers h) Finset.univ f
  choose r hr using fun a => he a (Finset.mem_univ a)
  exact ⟨e, r, fun a => by simpa [Algebra.smul_def] using congrArg Subtype.val (hr a)⟩

theorem WittSubspaceNs516.matrixLinearDef_4 [Fintype ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) {y : ι → K}
    {m : ℕ} {v : (Fin m → ι) → K} (core_arithmetic_eq_lem_15176 : WittSubspaceNs516 R y m v) (b : (Fin m → ι) → matrixLinearDef_4 K h)
    (hb : ∑ γ, (b γ : K) * prodDef_62 y γ = 0) : ∑ γ, (b γ : K) * v γ = 0 := by
  obtain ⟨e, r, hr⟩ := matrix_linear_exists_of_inj_lem_6 hinj hh b
  have hK : algebraMap R K h ^ e ≠ 0 := pow_ne_zero _ fun e => hh (hinj (by rw [e, map_zero]))
  have h1 := core_arithmetic_eq_lem_15176 r (by simp_rw [hr, mul_assoc, ← Finset.mul_sum, hb, mul_zero])
  simp_rw [hr, mul_assoc, ← Finset.mul_sum] at h1
  exact (mul_eq_zero.1 h1).resolve_left hK

def matrixLinearDef_402 {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [Fintype ι] {y : ι → K} {m : ℕ}
    (s : abs_exists_lem_108 B y m →ₗ[B] ((Fin m → ι) → B)) (v : (Fin m → ι) → R) : abs_exists_lem_108 B y m →ₗ[B] B :=
  ∑ δ, algebraMap R B (v δ) • (LinearMap.proj δ ∘ₗ s)

omit [Algebra R K] in
theorem sum_eq_lem_536 {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [Fintype ι] {y : ι → K}
    {m : ℕ} (s : abs_exists_lem_108 B y m →ₗ[B] ((Fin m → ι) → B)) (v : (Fin m → ι) → R) (u : abs_exists_lem_108 B y m) :
    matrixLinearDef_402 s v u = ∑ δ, algebraMap R B (v δ) * s u δ := by
  simp [matrixLinearDef_402, LinearMap.sum_apply, Algebra.smul_def]

theorem matrix_linear_eq_of_inj_sum_lem_2 [Fintype ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0)
    {y : ι → K} {m : ℕ} {s : abs_exists_lem_108 (matrixLinearDef_4 K h) y m →ₗ[matrixLinearDef_4 K h] ((Fin m → ι) → matrixLinearDef_4 K h)}
    (hs : ∀ u, ∑ γ, s u γ • IsSubmoduleLePred24 (matrixLinearDef_4 K h) y γ = u) {v : (Fin m → ι) → R}
    (core_arithmetic_eq_lem_15176 : WittSubspaceNs516 R y m fun γ => algebraMap R K (v γ)) (γ : Fin m → ι) :
    matrixLinearDef_402 s v (IsSubmoduleLePred24 (matrixLinearDef_4 K h) y γ) = algebraMap R _ (v γ) := by
  classical
  set x := s (IsSubmoduleLePred24 (matrixLinearDef_4 K h) y γ) with hx
  have h1 : ∑ δ, (x δ : K) * prodDef_62 y δ = prodDef_62 y γ := by
    have := congrArg Subtype.val (hs (IsSubmoduleLePred24 (matrixLinearDef_4 K h) y γ))
    simpa [Algebra.smul_def] using this
  have h2 := core_arithmetic_eq_lem_15176.matrixLinearDef_4 hinj hh (x - Pi.single γ 1) (by
    simp [sub_mul, Finset.sum_sub_distrib, h1, Pi.single_apply, apply_ite (fun z : matrixLinearDef_4 K h => (z : K))])
  apply Subtype.ext
  rw [sum_eq_lem_536]
  have h3 : ∀ δ, (((x - Pi.single γ (1 : matrixLinearDef_4 K h)) : (Fin m → ι) → matrixLinearDef_4 K h) δ : K) =
      x δ - if δ = γ then 1 else 0 := by
    intro δ
    by_cases e : δ = γ <;> simp [e]
  simp only [h3, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, sub_eq_zero] at h2
  simpa [mul_comm] using h2

theorem matrix_linear_eq_of_sum_lem_28 {B : Type} [CommRing B] [Algebra B K] [Fintype ι] {y : ι → K} {m : ℕ}
    {s : abs_exists_lem_108 B y m →ₗ[B] ((Fin m → ι) → B)} (hs : ∀ u, ∑ γ, s u γ • IsSubmoduleLePred24 B y γ = u)
    {φ ψ : abs_exists_lem_108 B y m →ₗ[B] B} (h : ∀ γ, φ (IsSubmoduleLePred24 B y γ) = ψ (IsSubmoduleLePred24 B y γ)) : φ = ψ := by
  ext u
  rw [← hs u, map_sum, map_sum]
  simp_rw [map_smul, h]

theorem matrix_linear_prop_of_inj_sum_lem [Fintype ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0)
    {y : ι → K} {m n : ℕ} (F : Fin n → (Fin m → ι) → R)
    (hF : ∀ j, WittSubspaceNs516 R y m fun γ => algebraMap R K (F j γ))
    (hgen : ∀ a : (Fin m → ι) → matrixLinearDef_4 K h,
      (∀ b : (Fin m → ι) → matrixLinearDef_4 K h, ∑ γ, (b γ : K) * prodDef_62 y γ = 0 → ∑ γ, (b γ : K) * a γ = 0) →
        ∃ z : Fin n → matrixLinearDef_4 K h, ∀ γ, (a γ : K) = ∑ j, (z j : K) * algebraMap R K (F j γ))
    [Module.Projective (matrixLinearDef_4 K h) (abs_exists_lem_108 (matrixLinearDef_4 K h) y m)] :
    ∃ l : Fin n → abs_exists_lem_108 (matrixLinearDef_4 K h) y m →ₗ[matrixLinearDef_4 K h] matrixLinearDef_4 K h,
      (∀ j γ, l j (IsSubmoduleLePred24 (matrixLinearDef_4 K h) y γ) = algebraMap R (matrixLinearDef_4 K h) (F j γ)) ∧
      ∃ t : Fin n → abs_exists_lem_108 (matrixLinearDef_4 K h) y m, ∀ u, u = ∑ j, l j u • t j := by
  obtain ⟨s, hs⟩ := sum_eq_lem_666 (matrixLinearDef_4 K h) y m
  have hl : ∀ j γ, matrixLinearDef_402 s (F j) (IsSubmoduleLePred24 (matrixLinearDef_4 K h) y γ) = algebraMap R (matrixLinearDef_4 K h) (F j γ) :=
    fun j γ => matrix_linear_eq_of_inj_sum_lem_2 hinj hh hs (hF j) γ
  refine ⟨fun j => matrixLinearDef_402 s (F j), hl, ?_⟩
  have h_step_hyp_46074 : ∀ γ, ∃ z : Fin n → matrixLinearDef_4 K h, ∀ δ,
      (s (IsSubmoduleLePred24 (matrixLinearDef_4 K h) y δ) γ : K) = ∑ j, (z j : K) * algebraMap R K (F j δ) := by
    intro γ
    refine hgen (fun δ => s (IsSubmoduleLePred24 (matrixLinearDef_4 K h) y δ) γ) fun b hb => ?_
    have h0 : ∑ δ, b δ • IsSubmoduleLePred24 (matrixLinearDef_4 K h) y δ = 0 :=
      Subtype.ext (by simpa [Algebra.smul_def] using hb)
    have h1 : ∑ δ, b δ * s (IsSubmoduleLePred24 (matrixLinearDef_4 K h) y δ) γ = 0 := by
      have := congrArg (fun u => s u γ) h0
      simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_zero,
        Pi.zero_apply] using this
    exact_mod_cast congrArg Subtype.val h1
  choose z hz using h_step_hyp_46074
  refine ⟨fun j => ∑ γ, z γ j • IsSubmoduleLePred24 (matrixLinearDef_4 K h) y γ, fun u => ?_⟩
  have key : ∀ γ, s u γ = ∑ j, z γ j * matrixLinearDef_402 s (F j) u := by
    intro γ
    have e := matrix_linear_eq_of_sum_lem_28 hs (φ := LinearMap.proj γ ∘ₗ s)
      (ψ := ∑ j, z γ j • matrixLinearDef_402 s (F j)) fun δ => by
        rw [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.sum_apply]
        simp_rw [LinearMap.smul_apply, hl, smul_eq_mul]
        apply Subtype.ext
        rw [hz γ δ]
        push_cast
        rfl
    simpa using LinearMap.congr_fun e u
  conv_lhs => rw [← hs u]
  simp_rw [key, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun γ _ => by rw [mul_comm]

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
