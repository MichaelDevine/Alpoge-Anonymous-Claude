import Proofs.WittVector.WittLocalizationAlgHomMem
import Proofs.WittVector.WittMvpolySubmoduleEq21
import Proofs.WittVector.WittMvpolyAlgHomLe2

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs793
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10058
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxStruct29
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : AuxStruct29 p α β κ)

private def wittDef_7 : WittVector p (AuxNs536 (aux_sym_7932 p) D.n α) := wittMvpolyRingHomDef p (aux_sym_7932 p) (aux_sym_3790 p (fun _ : α => D.n) (aux_sym_7932 p)) D.den

private theorem aux_mem_lem_966 {Q : AuxNs536 (aux_sym_7932 p) D.n α} {γ γ' : ℝ} (h : Q ∈ submoduleDef_45 p (fun _ : α => D.n) (aux_sym_7932 p) 1 γ)
    (hle : γ ≤ γ') : Q ∈ submoduleDef_45 p (fun _ : α => D.n) (aux_sym_7932 p) 1 γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h a ha).trans hle

private theorem aux_eq_lem_1097 : (p : ℝ) ^ D.n = (p : ℝ) ^ (D.n - 1) * p := by
  rw [← pow_succ, Nat.sub_add_cancel D.aux_sym_974]

private theorem aux_lem_4243 (j : ℕ) : (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n = (p : ℝ) ^ j / (p : ℝ) ^ (D.n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [D.aux_eq_lem_1097, pow_succ, mul_div_mul_right _ _ hp]

private theorem coeff_mem_lem_51 {j : ℕ} (hj : j < D.n) :
    D.wittDef_7.coeff j ∈ submoduleDef_45 p (fun _ : α => D.n) (aux_sym_7932 p) 1 (D.N * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n) := by
  have hu : (0 : ℝ) ≤ 1 * p / (p : ℝ) ^ D.n := by positivity
  have hm := aux_sym_5167.aux_sym_10678.AuxNs2322.aux_mono_lem_59 p (aux_sym_7932 p) D.n (ι := α) 1 hu
  have hK := aux_sym_5167.aux_sym_10678.AuxNs2322.alg_hom_mem_lem_37 p (aux_sym_7932 p) D.n (ι := α) 1 (1 * p / (p : ℝ) ^ D.n)
  have huni : ∀ a : α, aux_sym_6310.aux_sym_3264 (aux_sym_5167.aux_sym_10678.AuxNs2322.auxDef_13174 p (aux_sym_7932 p) D.n 1 (1 * p / (p : ℝ) ^ D.n)) 1 j
      (aux_sym_3790 p (fun _ : α => D.n) (aux_sym_7932 p) a) :=
    fun a => aux_sym_5167.aux_sym_10678.AuxNs2322.aux_lem_3834 p (aux_sym_7932 p) D.n (fun _ => le_rfl) a hj
  have hD := aux_sym_5167.aux_sym_10678.AuxNs2322.witt_alg_hom_of_mvpoly_lem_4 p (aux_sym_7932 p) hm hK zero_le_one huni D.mvpoly_fld_7
  have h : D.wittDef_7.coeff j ∈
      submoduleDef_45 p _ (aux_sym_7932 p) 1 ((((D.N : ℤ) * 1 * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n)) := hD j le_rfl
  refine D.aux_mem_lem_966 h (le_of_eq ?_)
  push_cast
  ring

private theorem coeff_mem_lem_8 :
    D.wittDef_7.coeff 0 ∈ submoduleDef_45 p (fun _ : α => D.n) (aux_sym_7932 p) 1 (D.N / (p : ℝ) ^ (D.n - 1)) := by
  refine D.aux_mem_lem_966 (D.coeff_mem_lem_51 D.aux_sym_974) (le_of_eq ?_)
  rw [mul_div_assoc, D.aux_lem_4243 0, pow_zero, mul_one_div]

private theorem witt_alg_hom_eq_lem_2 :
    wittMvpolyRingHomDef p (aux_sym_7932 p) D.aux_sym_10398 D.den = WittVector.map (algebraMap _ D.Field) D.wittDef_7 := by
  have aux_sym_5060 : (WittVector.map (algebraMap (AuxNs536 (aux_sym_7932 p) D.n α) D.Field)).comp
      (wittMvpolyRingHomDef p (aux_sym_7932 p) (aux_sym_3790 p (fun _ : α => D.n) (aux_sym_7932 p))) = wittMvpolyRingHomDef p (aux_sym_7932 p) D.aux_sym_10398 := by
    rw [wittMvpolyRingHomDef, comp_eval₂Hom, wittMvpolyRingHomDef]
    congr 1
  rw [← aux_sym_5060]
  rfl

private theorem coeff_ne_zero_lem_10 : D.wittDef_7.coeff 0 ≠ 0 := by
  intro h
  apply D.coeff_ne_zero_lem_5
  have aux_sym_2202 : (D.aux_sym_296 ∘ Sum.inl : α → WittVector p D.Field) = D.aux_sym_10398 := rfl
  rw [aux_sym_2202, D.witt_alg_hom_eq_lem_2, WittVector.map_coeff, h, map_zero]

private theorem alg_hom_coeff_lem_2 {j : ℕ} (hj : j < D.n) :
    ∃ B ∈ submoduleDef_45 p (fun _ : α => D.n) (aux_sym_7932 p) 1 (D.n * D.N * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n),
      algebraMap _ D.Field (D.wittDef_7.coeff 0 ^ (D.n * p ^ j)) * D.wittDef_26.coeff j = algebraMap _ D.Field B := by
  have hE : WittVector.map (algebraMap _ D.Field) D.wittDef_7 * D.wittDef_26 = 1 := by
    rw [← D.witt_alg_hom_eq_lem_2]
    exact D.aux_eq_lem_6626
  exact of_prime_lem_2 p (aux_sym_7932 p) D.n D.N D.wittDef_7 D.aux_sym_974 D.coeff_ne_zero_lem_10 (fun j hj => D.coeff_mem_lem_51 hj)
    D.wittDef_26 hE j hj

private def AuxNs3026 (e : ℕ) : Submodule (aux_sym_7932 p) D.Field where
  carrier := {y | ∃ Q ∈ submoduleDef_45 p (fun _ : α => D.n) (aux_sym_7932 p) 1 ((((D.n * D.N + 1) * e : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1)),
    algebraMap _ D.Field Q = algebraMap _ D.Field (D.wittDef_7.coeff 0) ^ (D.n * e) * y}
  zero_mem' := ⟨0, Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro y z ⟨Q, hQ, hy⟩ ⟨Q', hQ', hz⟩
    exact ⟨Q + Q', Submodule.add_mem _ hQ hQ', by rw [map_add, hy, hz, mul_add]⟩
  smul_mem' := by
    rintro c y ⟨Q, hQ, hy⟩
    refine ⟨c • Q, Submodule.smul_mem _ c hQ, ?_⟩
    simp only [Algebra.smul_def]
    rw [map_mul, hy, ← IsScalarTower.algebraMap_apply]
    ring

private theorem alg_hom_coeff_iff_lem {e : ℕ} {y : D.Field} : y ∈ D.AuxNs3026 e ↔
    ∃ Q ∈ submoduleDef_45 p (fun _ : α => D.n) (aux_sym_7932 p) 1 ((((D.n * D.N + 1) * e : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1)),
      algebraMap _ D.Field Q = algebraMap _ D.Field (D.wittDef_7.coeff 0) ^ (D.n * e) * y := Iff.rfl

private theorem aux_le_lem_5623 {e e' : ℕ} (h : e ≤ e') : D.AuxNs3026 e ≤ D.AuxNs3026 e' := by
  intro y hy
  obtain ⟨Q, hQ, h_step_34435⟩ := D.alg_hom_coeff_iff_lem.1 hy
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  refine D.alg_hom_coeff_iff_lem.2 ⟨Q * D.wittDef_7.coeff 0 ^ (D.n * k),
    D.aux_mem_lem_966 (aux_sym_3570 hQ (aux_mem_lem_1507 D.coeff_mem_lem_8 _)) ?_, ?_⟩
  · have e1 : ((((D.n * D.N + 1) * e : ℕ) : ℝ)) / (p : ℝ) ^ (D.n - 1) + ((D.n * k : ℕ) : ℝ) * (D.N / (p : ℝ) ^ (D.n - 1)) =
        (((D.n * D.N + 1) * e + D.n * k * D.N : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1) := by
      push_cast
      ring
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ hs.le
    exact_mod_cast (Nat.le_add_right _ k).trans (le_of_eq (by ring))
  · rw [map_mul, map_pow, h_step_34435, show D.n * (e + k) = D.n * e + D.n * k by ring, pow_add]
    ring

private theorem aux_lem_18197 {e e' : ℕ} {y z : D.Field} (hy : y ∈ D.AuxNs3026 e) (hz : z ∈ D.AuxNs3026 e') : y * z ∈ D.AuxNs3026 (e + e') := by
  obtain ⟨Q, hQ, h_step_34435⟩ := D.alg_hom_coeff_iff_lem.1 hy
  obtain ⟨Q', hQ', hQz⟩ := D.alg_hom_coeff_iff_lem.1 hz
  refine D.alg_hom_coeff_iff_lem.2 ⟨Q * Q', D.aux_mem_lem_966 (aux_sym_3570 hQ hQ') (le_of_eq ?_), ?_⟩
  · push_cast
    ring
  · rw [map_mul, h_step_34435, hQz, mul_add, pow_add]
    ring

private theorem aux_mem_lem_287 : (1 : D.Field) ∈ D.AuxNs3026 0 := by
  have h := aux_sym_5167.aux_sym_10678.AuxNs2322.aux_mem_lem_746 p (aux_sym_7932 p) (dep := fun _ : α => D.n) 1 (1 : aux_sym_7932 p)
  rw [C_1] at h
  exact D.alg_hom_coeff_iff_lem.2 ⟨1, D.aux_mem_lem_966 h (le_of_eq (by simp)), by simp⟩

private theorem aux_mem_lem_496 {e : ℕ} {y : D.Field} (hy : y ∈ D.AuxNs3026 e) (k : ℕ) : y ^ k ∈ D.AuxNs3026 (k * e) := by
  induction k with
  | zero => simpa using D.aux_mem_lem_287
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact D.aux_lem_18197 ih hy

private theorem coeff_mem_lem_60 (a : α) {j : ℕ} (hj : j < D.n) : (D.aux_sym_10398 a).coeff j ∈ D.AuxNs3026 (p ^ j) := by
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hX : (aux_sym_3790 p (fun _ : α => D.n) (aux_sym_7932 p) a).coeff j ∈
      submoduleDef_45 p (fun _ : α => D.n) (aux_sym_7932 p) 1 ((((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n)) :=
    aux_sym_5167.aux_sym_10678.AuxNs2322.aux_lem_3834 p (aux_sym_7932 p) D.n (τ := 1) (t₀ := 1) (fun _ => le_rfl) a hj j le_rfl
  refine D.alg_hom_coeff_iff_lem.2 ⟨(aux_sym_3790 p (fun _ : α => D.n) (aux_sym_7932 p) a).coeff j * D.wittDef_7.coeff 0 ^ (D.n * p ^ j),
    D.aux_mem_lem_966 (aux_sym_3570 hX (aux_mem_lem_1507 D.coeff_mem_lem_8 _)) (le_of_eq ?_), ?_⟩
  · have e1 : (((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n) = (p : ℝ) ^ j / (p : ℝ) ^ (D.n - 1) := by
      rw [← D.aux_lem_4243 j]
      push_cast
      ring
    rw [e1]
    field_simp
    push_cast
    ring
  · rw [map_mul, map_pow, mul_comm]
    rfl

private theorem coeff_mem_lem {j : ℕ} (hj : j < D.n) : D.wittDef_26.coeff j ∈ D.AuxNs3026 (p ^ j) := by
  obtain ⟨B, hB, h_step_31046⟩ := D.alg_hom_coeff_lem_2 hj
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  refine D.alg_hom_coeff_iff_lem.2 ⟨B, D.aux_mem_lem_966 hB ?_, by rw [← h_step_31046, map_pow]⟩
  rw [mul_div_assoc, D.aux_lem_4243 j, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hs.le
  push_cast
  nlinarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j]

private theorem coeff_option_mem_lem (v : aux_sym_384 fun _ : Option α => D.n) :
    ((fun o : Option α => o.elim D.wittDef_26 D.aux_sym_10398) v.1.1).coeff v.1.2 ∈ D.AuxNs3026 (p ^ v.1.2) := by
  obtain ⟨⟨o, j⟩, hj⟩ := v
  cases o with
  | none => exact D.coeff_mem_lem hj
  | some a => exact D.coeff_mem_lem_60 a hj

private theorem finsupp_option_mem_lem (m : aux_sym_87 fun _ : Option α => D.n) :
    ev (aux_sym_7932 p) _ (fun o : Option α => o.elim D.wittDef_26 D.aux_sym_10398) (monomial m (1 : aux_sym_7932 p)) ∈
      D.AuxNs3026 (Finsupp.weight (fun v : aux_sym_384 (fun _ : Option α => D.n) => p ^ v.1.2) m) := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · rw [monomial_zero', C_1, map_one, map_zero]
    exact D.aux_mem_lem_287
  · intro f g hf hg
    rw [← mul_one (1 : aux_sym_7932 p), ← monomial_mul_monomial, map_mul, map_add]
    exact D.aux_lem_18197 hf hg
  · intro v k
    rw [← X_pow_eq_monomial, map_pow, Finsupp.weight_single, smul_eq_mul]
    have h : ev (aux_sym_7932 p) _ (fun o : Option α => o.elim D.wittDef_26 D.aux_sym_10398) (X v) =
        ((fun o : Option α => o.elim D.wittDef_26 D.aux_sym_10398) v.1.1).coeff v.1.2 := by
      rw [ev, aeval_X]
    rw [h]
    exact D.aux_mem_lem_496 (D.coeff_option_mem_lem v) k

private theorem aux_lem_28964 (m : aux_sym_87 fun _ : Option α => D.n) :
    aux_sym_377 p 1 m = (Finsupp.weight (fun v : aux_sym_384 (fun _ : Option α => D.n) => p ^ v.1.2) m : ℕ) / (p : ℝ) ^ (D.n - 1) := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · simp [aux_sym_377]
  · intro f g hf hg
    rw [aux_sym_377, map_add, ← aux_sym_377, ← aux_sym_377, hf, hg, map_add, Nat.cast_add, add_div]
  · intro v k
    rw [aux_sym_377, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, one_mul, aux_sym_3308,
      Nat.cast_mul, Nat.cast_pow, D.aux_lem_4243 v.1.2]
    ring

theorem aux_lem_4706 {b : ℕ} {y : D.Field} (hy : y ∈ D.aux_decl_369 b) :
    ∃ Q ∈ submoduleDef_45 p (fun _ : α => D.n) (aux_sym_7932 p) 1 ((D.n * D.N + 1) * b : ℕ),
      algebraMap _ D.Field Q = algebraMap _ D.Field D.coeffDef_34 ^ (D.n * b) * y := by
  obtain ⟨F, hF, h_step_16711⟩ := Submodule.mem_map.1 hy
  rw [AlgHom.toLinearMap_apply] at h_step_16711
  subst h_step_16711
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hmem : ev (aux_sym_7932 p) _ (fun o : Option α => o.elim D.wittDef_26 D.aux_sym_10398) F ∈ D.AuxNs3026 (b * p ^ (D.n - 1)) := by
    rw [F.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [show monomial m (F.coeff m) = F.coeff m • monomial m (1 : aux_sym_7932 p) by rw [smul_monomial, smul_eq_mul, mul_one],
      map_smul]
    refine Submodule.smul_mem _ _ (D.aux_le_lem_5623 ?_ (D.finsupp_option_mem_lem m))
    have h1 := aux_sym_6919.1 hF m hm
    rw [D.aux_lem_28964 m, div_le_iff₀ hs] at h1
    exact_mod_cast h1
  obtain ⟨Q, hQ, h_step_34435⟩ := D.alg_hom_coeff_iff_lem.1 hmem
  refine ⟨Q, D.aux_mem_lem_966 hQ (le_of_eq ?_), ?_⟩
  · push_cast
    field_simp
  · rw [h_step_34435, show D.coeffDef_34 = D.wittDef_7.coeff 0 ^ p ^ (D.n - 1) from rfl, map_pow, ← pow_mul]
    congr 2
    ring

end AuxStruct29
end aux_sym_5167.AuxNs1036.AuxNs793
