import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly102
import Proofs.MvPolynomial.MvpolyPolyMatrixMem11

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7103.aux_sym_5800
open Matrix MvPolynomial aux_sym_6671.H aux_sym_6671.N aux_sym_6671.N.AuxNs2693 aux_sym_4729.aux_sym_7103.AuxNs238
open Finsupp (degree)
open aux_sym_9078.aux_sym_3096 (aux_sym_5800 aux_sym_4958)
open aux_sym_4729.K (aux_sym_2733 aux_sym_5 aux_sym_10768)
theorem finrank_ring_hom_eq_zero_of_submodule_lem (K : AuxStruct297) [FiniteDimensional ℚ K] {D₀ : ℕ} (d0 : 0 < D₀)
    (hD : ∀ z ∈ K, z ∈ Submodule.span ℚ {ω | aux_sym_2788 K D₀ ω}) :
    ∃ (T : ℂ →+ ℂ) (c : ℕ), c = Module.finrank ℚ K + 2 * D₀ ∧ (∀ x z, (∀ τ : ℂ ≃+* ℂ, τ x = x) → T (z * x) = T z * x) ∧
    (∀ D e ω z, D ≤ 2 ^ e → aux_sym_2788 K D₀ ω → aux_sym_2788 K D z → ∃ m : ℤ, (m : ℂ) = (D₀ * D : ℕ) * T (ω * z) ∧ |m| ≤ 2 ^ (c + 2 * e)) ∧
    0 < D₀ ∧ ∀ z ∈ K, (∀ ω, aux_sym_2788 K D₀ ω → T (ω * z) = 0) → z = 0 := by
  classical
  choose τ hτ using fun σ : K →ₐ[ℚ] ℂ => (aux_sym_9078.F.aux_lem_3728 K.toSubfield aux_sym_4293).1 σ.toRingHom
  obtain ⟨T, hT⟩ : ∃ T : ℂ →+ ℂ, ∀ z, T z = ∑ σ, τ σ z := ⟨∑ σ, (τ σ).toAddMonoidHom, fun z => AddMonoidHom.finsetSum_apply _ _ _⟩
  have t1 : ∀ z : K, algebraMap ℚ ℂ (Algebra.trace ℚ K z) = T z := fun z =>
    (trace_eq_sum_embeddings ℂ).trans ((hT z).trans (Finset.sum_congr rfl fun σ _ => hτ σ z)).symm
  have t2 : ∀ x z, (∀ τ : ℂ ≃+* ℂ, τ x = x) → T (z * x) = T z * x := fun x z h => by simp only [hT, map_mul, h, Finset.sum_mul]
  refine ⟨T, Fintype.card (K →ₐ[ℚ] ℂ) + 2 * D₀, by rw [AlgHom.card], t2, fun D e ω z l h h' => ?_, d0, fun z m h => ?_⟩
  · have s := h.mul h'
    have s' := (aux_lem_16714 (le_refl (D₀ * D))).mul s
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ)
      ((isIntegral_algHom_iff (K.val.restrictScalars ℤ) K.val.injective (x := ⟨_, s'.1⟩)).1 s.2.1))
    have e1 : (m : ℂ) = T ((D₀ * D : ℕ) * (ω * z)) := by rw [← t1 ⟨_, s'.1⟩, ← hm]; simp
    refine ⟨m, by rw [e1, mul_comm, t2 _ _ fun τ => map_natCast τ _, mul_comm], ?_⟩
    have := (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul Finset.univ _ _ fun σ _ => s'.2.2 (τ σ))
    rw [← hT, ← e1, Complex.norm_intCast, nsmul_eq_mul] at this
    have aux_sym_1247 := Nat.mul_le_mul (D₀.lt_two_pow_self).le l
    have aux_sym_2187 : Fintype.card (K →ₐ[ℚ] ℂ) * (D₀ * D * (D₀ * D)) ≤ 2 ^ (Fintype.card (K →ₐ[ℚ] ℂ) + 2 * D₀ + 2 * e) :=
      (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.mul_le_mul aux_sym_1247 aux_sym_1247)).trans_eq (by ring)
    rw [Finset.card_univ] at this
    have aux_sym_3490 : |(m : ℝ)| ≤ 2 ^ (Fintype.card (K →ₐ[ℚ] ℂ) + 2 * D₀ + 2 * e) := this.trans (by exact_mod_cast aux_sym_2187)
    exact_mod_cast aux_sym_3490
  · have k : ∀ y ∈ Submodule.span ℚ {ω | aux_sym_2788 K D₀ ω}, T (y * z) = 0 := fun y o => by
      induction o using Submodule.span_induction with
      | mem y o => exact h y o
      | zero => rw [zero_mul, map_zero]
      | add a b _ _ p q => rw [add_mul, map_add, p, q, add_zero]
      | smul a b _ p => rw [smul_mul_assoc, map_rat_smul, p, smul_zero]
    refine congrArg Subtype.val ((traceForm_nondegenerate ℚ K).1 ⟨z, m⟩ fun y => ?_)
    rw [Algebra.traceForm_apply, ← map_eq_zero (algebraMap ℚ ℂ), t1, mul_comm]
    exact k _ (hD _ y.2)
theorem aux_lem_30738 (K : AuxStruct297) [FiniteDimensional ℚ K] {D₀ : ℕ} (d0 : 0 < D₀)
    (hD : ∀ z ∈ K, z ∈ Submodule.span ℚ {ω | aux_sym_2788 K D₀ ω}) :
    ∃ c₀ : ℕ, c₀ = Module.finrank ℚ K + 2 * D₀ ∧ ∀ (ι E : Type) (s : Finset ι) (c : E → ι → ℂ) (b : E → ℂ) (D e m v : ℕ)
    (x : ι → ℂ), 0 < D → D ≤ 2 ^ e → s.card ≤ m → v = (2 * m + 2 * (c₀ + 2 * e)) * (m + 1) →
    (∀ α, aux_sym_2788 K D (b α) ∧ ∀ i ∈ s, aux_sym_2788 K D (c α i)) → (∀ i (τ : ℂ ≃+* ℂ), τ (x i) = x i) → (∀ α, b α + ∑ i ∈ s, x i * c α i = 0) →
    ∃ (Δ : ℕ) (X : ι → ℤ), 0 < Δ ∧ Δ ≤ 2 ^ v ∧ (∀ i ∈ s, |X i| ≤ 2 ^ v) ∧ ∀ α, Δ * b α + ∑ i ∈ s, X i * c α i = 0 := by
  obtain ⟨T, c₀, e₀, t1, t2, -, aux_sym_9222⟩ := finrank_ring_hom_eq_zero_of_submodule_lem K d0 hD
  refine ⟨c₀, e₀, fun ι E s c b D e m v x p l hm aux_sym_6589 h hx hs => ?_⟩
  choose b' aux_sym_8407 aux_sym_6691 using fun a : E × {ω // aux_sym_2788 K D₀ ω} => t2 D e _ _ l a.2.2 (h a.1).1.aux_sym_191
  choose c' c1 c2 using fun (a : E × {ω // aux_sym_2788 K D₀ ω}) (i : s) => t2 D e _ _ l a.2.2 ((h a.1).2 i i.2)
  have k : ∀ (y : ι → ℂ) (δ : ℂ), (∀ i (τ : ℂ ≃+* ℂ), τ (y i) = y i) → (∀ τ : ℂ ≃+* ℂ, τ δ = δ) → ∀ a,
      ∑ i : s, c' a i * y i - δ * b' a = (D₀ * D : ℕ) * T (a.2 * (δ * b a.1 + ∑ i ∈ s, y i * c a.1 i)) := fun y δ h1 h2 a => by
    rw [aux_sym_8407, mul_neg, map_neg, mul_add, map_add, mul_comm δ (b _), ← mul_assoc a.2.1, t1 _ _ h2, Finset.mul_sum, map_sum, mul_add,
      Finset.mul_sum, ← Finset.sum_coe_sort s, Finset.sum_congr rfl fun i _ => show c' a i * y i =
        (D₀ * D : ℕ) * T (a.2 * (y i * c a.1 i)) by rw [c1, mul_comm (y i), ← mul_assoc a.2.1, t1 _ _ (h1 i), mul_assoc]]
    ring
  obtain ⟨Δ, X, x1, aux_sym_9368, aux_sym_9616, aux_sym_647⟩ := aux_sym_9096 c' b' (by simpa using hm) (fun a => ⟨aux_sym_6691 a, c2 a⟩) (fun i => x i) fun a => by
    have := k x 1 hx (fun τ => map_one τ) a
    rwa [one_mul, one_mul, hs, mul_zero, map_zero, mul_zero, sub_eq_zero] at this
  obtain ⟨X', hX⟩ : ∃ X' : ι → ℤ, ∀ i : s, X' i = X i := ⟨_, Subtype.val_injective.extend_apply X 0⟩
  refine ⟨Δ, X', x1, by rw [aux_sym_6589]; exact aux_sym_9368, fun i m => by rw [aux_sym_6589, hX ⟨i, m⟩]; exact aux_sym_9616 _,
    fun α => aux_sym_9222 _ (add_mem (mul_mem (natCast_mem K _) (h α).1.1)
    (sum_mem fun i m => mul_mem (intCast_mem K _) ((h α).2 i m).1)) fun ω o => ?_⟩
  have := k (fun i => X' i) Δ (fun i τ => map_intCast τ _) (fun τ => map_natCast τ _) (α, ⟨ω, o⟩)
  simp only [hX] at this
  rw [sub_eq_zero.2 (by exact_mod_cast aux_sym_647 _)] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 (Nat.mul_pos d0 p).ne')
theorem aux_lem_23817 : aux_sym_4729.aux_sym_7103.aux_sym_5562 := fun r₀ K r b ⟨_, aux_sym_5336, d₀, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ l => by
  have : aux_sym_2733 (aux_sym_10768 b) (Module.finrank ℚ K) 0 := ⟨aux_sym_5336⟩
  have : aux_sym_2733 (aux_sym_10768 b) d₀ 0 := ⟨aux_sym_5555⟩
  have : aux_sym_2733 (aux_sym_10768 b) r 0 := ⟨l⟩
  obtain ⟨c₀, e₀, aux_sym_10448⟩ := aux_lem_30738 K aux_sym_3657 aux_sym_9236
  have : aux_sym_2733 (aux_sym_10768 b) c₀ 2 := ⟨e₀ ▸ aux_sym_5 _ _ _⟩
  clear e₀
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (K →ₐ[ℚ] ℂ) = n := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℕ, m = fun W => n * W * (W * (n * W) + 1) ^ r := ⟨_, rfl⟩
  have : aux_sym_2733 (aux_sym_10768 b) n 0 := ⟨by rw [← hn, AlgHom.card]; exact aux_sym_5336⟩
  have pm : aux_sym_8800 (aux_sym_10768 b) 8 m := by
    rw [hm]
    repeat' with_reducible first
      | exact aux_sym_8800.const (aux_sym_5 _ _ _) | exact aux_sym_8800.aux_decl_6 | apply aux_sym_8800.add | apply aux_sym_8800.mul | refine aux_sym_8800.pow ?_ (aux_sym_5 _ _ _)
  obtain ⟨c, _, hc⟩ : aux_sym_2723 (aux_sym_10768 b) 28 fun W =>
      m W + (2 * m W + 2 * (c₀ + 2 * (3 * W * (2 * (n * W) + 2 * (W * (n * W)))))) * (m W + 1) *
      (n * W + 1) + W * (n * W) + n * W := aux_sym_8800.ex (by
    repeat' with_reducible first
      | exact pm.up (by decide) | exact aux_sym_8800.const (aux_sym_5 _ _ _) | exact aux_sym_8800.aux_decl_6 | apply aux_sym_8800.add | apply aux_sym_8800.mul | refine aux_sym_8800.pow ?_ (nb _ _ _))
  refine ⟨c + n, aux_sym_5 (aux_sym_10768 b) _ 30, fun A _ _ N R ι t f j d M H p h p1 p2 aux_sym_838 aux_sym_2364 => ?_⟩
  obtain ⟨D₁, aux_sym_1531, D1, hD⟩ := le_of_complex_lem_76 h
  have p0 : 0 < D₁ * 2 ^ M := by positivity
  replace hD := fun a m => (hD a m).up ((dvd_mul_right D₁ (2 ^ M)).trans (dvd_pow_self _ one_ne_zero)) (pow_pos p0 1)
  have aux_sym_7230 := fun a => aux_lem_26767 (R := R) (t := t) (y := f a) p0 (dvd_mul_left _ _) (fun i w l => hD _ (.inl ⟨i, w, l, rfl⟩))
    fun w l => hD _ (.inr ⟨a, w, l, rfl⟩)
  obtain ⟨P, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := ring_hom_alg_hom_eq_of_mvpoly_lem_2 K (fun a e ν w l => (aux_sym_7230 a e ν w l).1) ⟨p1, rfl, aux_sym_838⟩ aux_sym_2364
  rw [hn] at aux_sym_1323
  have aux_sym_2416 : 2 ≤ M + H + j + d + 2 := by omega
  have y := (hc _ aux_sym_2416).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c n))
  have d0 := Nat.mul_le_mul (Nat.le_add_left n c) p2
  have d1 : n * p.natDegree ≤ n * (M + H + j + d + 2) := Nat.mul_le_mul_left _ (by omega)
  have d2 := Nat.mul_le_mul (show j ≤ M + H + j + d + 2 by omega) d1
  have e1 : D₁ * 2 ^ M ≤ 2 ^ (3 * (M + H + j + d + 2)) := (Nat.mul_le_mul_right _ D1).trans (by
    rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
  beta_reduce at y
  generalize n * p.natDegree = D at aux_sym_1323 d0 d1 d2
  generalize M + H + j + d + 2 = W at y d1 d2 e1 ⊢
  have c1 : (aux_sym_9982 r j D).card ≤ m W := by
    rw [hm]; exact card_lem_4.trans (Nat.mul_le_mul d1 (Nat.pow_le_pow_left (Nat.succ_le_succ d2) r))
  obtain ⟨Δ, X, x1, aux_sym_9368, aux_sym_9616, aux_sym_647⟩ := aux_sym_10448 _ (ι × {w : List (Fin N) // w.length ≤ M}) (aux_sym_9982 r j D)
    (fun a i => R.aux_sym_3864 a.2 (aux_sym_176 t i.2 * f a.1 ^ i.1)) (fun a => R.aux_sym_3864 a.2 (f a.1 ^ D)) _ _ _ _ (fun i => (P.coeff i.1).coeff i.2)
    (pow_pos p0 (2 * (n * W) + 2 * (W * (n * W)))) ((Nat.pow_le_pow_left e1 _).trans_eq (pow_mul _ _ _).symm) c1 rfl
    (fun a => ⟨by simpa using (aux_sym_7230 a.1 D 0 _ a.2.2).le p0 (by rw [map_zero]; omega), fun i k => (aux_sym_7230 a.1 _ _ _ a.2.2).le p0 (by
      have := (aux_iff_lem_1249.1 k).2.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have := (aux_iff_lem_1249.1 k).1
      omega)⟩) (fun i => aux_sym_1492 _ _) fun a => by
      have := aux_sym_4257 a.1 _ a.2.2
      rw [aux_sym_1323.eq, poly_alg_hom_mem_of_ring_hom_lem] at this
      exact this
  generalize (2 * m W + 2 * (c₀ + 2 * (3 * W * (2 * (n * W) + 2 * (W * (n * W)))))) * (m W + 1) = v at y aux_sym_9368 aux_sym_9616
  have k := poly_lem_169 (j := j) (D := D) fun i => (Δ : ℤ) ^ (D - (i.1 + 1)) * X i
  refine ⟨Δ, _, x1, ⟨k.1, k.2.1.trans_le (by omega), poly_coeff_of_card_lem (v := v * (n * W + 1)) (fun i l => ?_) (by omega) (by omega)⟩,
    k.2.1.trans_le d0, k.aux_decl_152, fun a w l => mul_left_cancel₀ (Nat.cast_ne_zero.2 x1.ne' : (Δ : ℂ) ≠ 0) ?_⟩
  · rw [abs_mul, abs_pow, Nat.abs_cast, pow_mul, pow_succ]
    exact mul_le_mul ((pow_le_pow_left₀ Δ.cast_nonneg (by exact_mod_cast aux_sym_9368) _).trans (pow_le_pow_right₀
      (one_le_pow₀ one_le_two) (by omega))) (aux_sym_9616 i l) (abs_nonneg _) (by positivity)
  have s : ∀ (g : A) e, R.aux_sym_3864 w (g * ((Δ : A) * f a) ^ e) = Δ ^ e * R.aux_sym_3864 w (g * f a ^ e) := fun g e => by
    rw [← map_natCast (algebraMap ℂ A), ← Algebra.smul_def, smul_pow, mul_smul_comm, aux_sym_2515, _root_.map_smul, ← aux_sym_2515, smul_eq_mul]
  have aux_sym_3929 : Δ * R.aux_sym_3864 w (f a ^ D) + ∑ i ∈ aux_sym_9982 r j D, X i * R.aux_sym_3864 w (aux_sym_176 t i.2 * f a ^ i.1) = 0 := aux_sym_647 (a, ⟨w, l⟩)
  rw [RingHom.ext_int (Int.castRingHom A) ((algebraMap ℂ A).comp (Int.castRingHom ℂ)), poly_alg_hom_mem_of_ring_hom_lem, mul_zero, ← mul_zero ((Δ : ℂ) ^ D),
    ← aux_sym_3929, ← one_mul ((_ * f a) ^ D), s, one_mul, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, mul_left_comm]
  refine congrArg _ (Finset.sum_congr rfl fun i k => ?_)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show i.1 + 1 ≤ D from (aux_iff_lem_1249.1 k).1)
  rw [s, Nat.add_sub_cancel_left, eq_intCast]
  push_cast
  ring
end aux_sym_6671.aux_sym_7103.aux_sym_5800
