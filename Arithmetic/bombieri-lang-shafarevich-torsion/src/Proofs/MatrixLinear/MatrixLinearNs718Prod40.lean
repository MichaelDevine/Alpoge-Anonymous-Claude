import Proofs.ArtinGalois.MatrixLinearNs718SumProdMem
set_option autoImplicit false

namespace MatrixLinearNs2160.MatrixLinearNs718
open Submodule MvPolynomial ArtinGaloisNs818 Filter
noncomputable section
variable {ν : MatrixLinearNs1586} {k Ω Y R : Type} [Field k] [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [Algebra k Ω]
  [Algebra k Y] [Algebra k R] {S : ArtinGaloisNs818 ν Ω Y R} {i j a n e : ℕ} {g ρ : R}
  {p : ℕ} {C : R →+ R}
variable (S) in
def prodDef_40 (α : Fin ν.κ → ℕ) : R := ∏ i, algebraMap Y R (S.y i) ^ α i
theorem sum_mem_lem_1316 (α β : Fin ν.κ → ℕ) : prodDef_40 S (α + β) = prodDef_40 S α * prodDef_40 S β := by simp only [prodDef_40, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
theorem sum_mem_lem_352 (α : Fin ν.κ → ℕ) : prodDef_40 S α ∈ S.P ^ ∑ i, α i := sum_prod_mem_of_witt_lem fun i => pow_mem_pow _ (artin_galois_le_lem_1590 i) _
structure CoreArithmeticNs816 (S : ArtinGaloisNs818 ν Ω Y R) (p : ℕ) (C : R →+ R) : Prop where
  pos : 0 < p
  lin : ∀ a b, C (a ^ p * b) = a * C b
  mon : ∀ (c : Ω) α, (∀ i, α i < p) → C (c • prodDef_40 S α) ∈ (1 : Submodule Ω R) ∧ ((∃ i, α i + 1 ≠ p) → C (c • prodDef_40 S α) = 0)
  one : ∃ c : Ω, C (c • prodDef_40 S fun _ => p - 1) = 1
  tr : ∀ g, artinGaloisDef_682 Y (C g) = C (artinGaloisDef_682 Y g)
  tau : ∀ g, S.τ (C g) = C (S.τ g)
theorem matrix_linear_prop_of_prime_lem_26 (matrix_linear_eq_lem_536 : IsMatrixLinearExistsPred424) (polynomial_rings_prop_of_matrix_det_lem_6 : IsDetExistsPred26) (matrix_linear_eq_lem_3254 : IsDerivNormExistsPred6) [CharP k p] [PerfectField k] (hp : p.Prime) (h : S.ConvexMeasureSitesNs2 k) (c : MatrixLinearNs240 p S.z C) :
    CoreArithmeticNs816 S p C := by
  obtain ⟨⟨D₀, f₀⟩, ⟨D₁, f₁⟩, D, f, j, e⟩ := h.fr
  obtain ⟨C₀, c₀⟩ := matrix_linear_eq_lem_536 p k Ω _ _ _ hp f₀
  obtain ⟨C₁, c₁⟩ := matrix_linear_eq_lem_536 p k Y _ _ _ hp f₁
  obtain ⟨C', c', q⟩ := polynomial_rings_prop_of_matrix_det_lem_6 p k R _ _ _ hp f C _ c j
  have := h.tow.1
  have := charP_of_injective_algebraMap (algebraMap k Y).injective p
  have := charP_of_injective_algebraMap (algebraMap k R).injective p
  have m : ∀ (β : Fin ν.q → Fin p) (α : Fin ν.κ → Fin p), C ((∏ i, S.t i ^ (β i).1) • prodDef_40 S fun i => α i) =
      if (∀ i, (β i).1 + 1 = p) ∧ ∀ i, (α i).1 + 1 = p then 1 else 0 := fun β α => by
    simpa only [Fintype.prod_sum_type, Sum.forall, Sum.elim_inl, Sum.elim_inr, z, Function.comp_apply, prodDef_40, Algebra.smul_def, map_prod,
      map_pow, IsScalarTower.algebraMap_apply Ω Y R] using c.mon (Sum.elim β α)
  have l : p - 1 < p := Nat.sub_lt hp.pos one_pos
  refine ⟨hp.pos, c.lin, fun a α b => ?_, ⟨_, (m (fun _ => ⟨_, l⟩) fun _ => ⟨_, l⟩).trans (if_pos ⟨fun _ => Nat.sub_add_cancel hp.pos,
    fun _ => Nat.sub_add_cancel hp.pos⟩)⟩, fun g => ?_, fun g => ?_⟩
  · obtain ⟨s, rfl⟩ := c₀.gen a
    have := fun β => m β fun i => ⟨_, b i⟩
    simp only [Finset.sum_smul, map_sum, mul_smul, Algebra.smul_def (s _ ^ p), map_pow, c.lin, this]
    exact ⟨sum_mem fun β _ => by split_ifs <;> simp, fun ⟨i, n⟩ => Finset.sum_eq_zero fun β _ => by
      rw [if_neg fun r => n (r.2 i), mul_zero]⟩
  · obtain ⟨a, b⟩ := matrix_linear_eq_lem_3254 p Y R _ (algebraMap Y R) _ C₁ C hp c₁ c
    rw [artinGaloisDef_682, artinGaloisDef_682, ← artin_galois_eq_lem_9256, ← artin_galois_eq_lem_9256, a, b]
  · rw [e, e, ← (matrix_linear_eq_lem_3254 p R R _ S.φ _ C C' hp c c').2, div_eq_of_eq_mul j ((congrArg C (div_mul_cancel₀ g j)).symm.trans (q _))]
namespace CoreArithmeticNs816
variable (c : CoreArithmeticNs816 S p C)
include c
theorem val_iff_lem_160 (a : Ω) (α) : C (a • prodDef_40 S α) = prodDef_40 S (fun i => α i / p) * C (a • prodDef_40 S fun i => α i % p) := by
  rw [← c.lin, mul_smul_comm]
  simp only [prodDef_40, ← Finset.prod_pow, ← pow_mul, ← Finset.prod_mul_distrib, ← pow_add, Nat.div_add_mod']
theorem P (m : g ∈ S.P ^ j) (l : j + (ν.κ + 1) ≤ p * (i + (ν.κ + 1))) : C g ∈ S.P ^ i := by
  obtain ⟨Q, d, rfl⟩ := mvpoly_poly_tot_deg_le_lem_170 m
  rw [aeval_def, eval₂_eq', map_sum]
  refine sum_mem fun α q => ?_
  rw [← Algebra.smul_def]
  refine (congrArg (· ∈ _) (c.val_iff_lem_160 _ α)).mpr ?_
  obtain ⟨u, v⟩ := c.mon (Q.coeff α) (fun i => α i % p) fun i => Nat.mod_lt _ c.pos
  by_cases w : ∃ i, α i % p + 1 ≠ p
  · rw [v w, mul_zero]; exact zero_mem _
  refine mvpoly_poly_tot_deg_exists_lem_12 ?_ ((mul_one (S.P ^ _)).le (mul_mem_mul (sum_mem_lem_352 _) u))
  have := Finset.sum_congr (s₁ := .univ) rfl fun i _ => (congrArg (· + 1) (Nat.div_add_mod (α i) p)).symm.trans
    (congrArg (p * (α i / p) + ·) (not_not.1 (not_exists.1 w i)))
  have t := ((Finsupp.sum_fintype α (fun _ e => e) fun _ => rfl).symm.trans_le (le_totalDegree q)).trans d
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, smul_eq_mul] at this
  exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_left (a := p) (by nlinarith))
theorem MatrixLinearNs1736 (n a : ℕ) (g : R) : C (S.MatrixLinearNs1736 n (a * p) g) = S.MatrixLinearNs1736 n a (C g) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [ArtinGaloisNs818.MatrixLinearNs1736, T, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← c.tau, pow_mul, c.lin, mul_right_comm a p, ih]
variable (h : S.ConvexMeasureSitesNs2 k)
include h
theorem sum_eq_lem_20 (m : ρ ∈ S.V ^ i) (z : ρ ≠ 0) (l : ν.D * (i + 2 * ν.d) < p) : ∃ θ ∈ S.V ^ (ν.κ * (p - 1) + ν.D * (i + 2 * ν.d)),
    ∀ a : Ω, C (a • (ρ * θ)) = C (a • prodDef_40 S fun _ => p - 1) := by
  obtain ⟨N, q, n, r⟩ := h.sumDef m z
  obtain ⟨θ, t, r⟩ := r 1 0 fun l => by rw [one_mul, zero_add]; exact h.mvpoly_poly_eq_lem_4 (h.bas.2.2 l)
  obtain ⟨Q, d, rfl⟩ := mvpoly_poly_tot_deg_le_lem_170 q
  obtain ⟨α, s⟩ := support_nonempty.2 (fun e : Q = 0 => n (by rw [e, map_zero]))
  have b : ∀ α ∈ Q.support, ∀ i, α i < p := fun α s i => ((monomial_le_degreeOf i s).trans ((degreeOf_le_totalDegree Q i).trans d)).trans_lt l
  refine ⟨(Q.coeff α)⁻¹ • (prodDef_40 S (fun i => p - 1 - α i) * θ), smul_mem _ _ (h.mul (pow_le_pow_left' h.artin_galois_le_lem_2812 _ (sum_mem_lem_352 _)) t (Nat.add_le_add_right
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => Nat.sub_le _ _).trans_eq (by simp)) _)), fun a => ?_⟩
  rw [mul_smul_comm, mul_left_comm, ← r, mul_one, aeval_def, eval₂_eq', Finset.mul_sum, Finset.smul_sum, Finset.smul_sum, map_sum,
    Finset.sum_eq_single_of_mem α s fun β s' n => ?_] <;> rw [← Algebra.smul_def, mul_smul_comm]
  · rw [inv_smul_smul₀ (mem_support_iff.1 s)]
    exact congrArg (C <| a • ·) ((sum_mem_lem_1316 _ α).symm.trans (congrArg _ (funext fun i => Nat.sub_add_cancel (Nat.le_sub_one_of_lt (b α s i)))))
  · obtain ⟨i, n⟩ := DFunLike.ne_iff.1 n
    rw [smul_smul, smul_smul]
    refine (congrArg (C <| _ • ·) (sum_mem_lem_1316 _ β).symm).trans ((c.val_iff_lem_160 _ _).trans (mul_eq_zero_of_right _ ((c.mon _ _ fun i =>
      Nat.mod_lt _ c.pos).2 ⟨i, ?_⟩)))
    have := b α s i
    have := b β s' i
    show (p - 1 - α i + β i) % p + 1 ≠ p
    obtain u | u := lt_or_ge (p - 1 - α i + β i) p
    · rw [Nat.mod_eq_of_lt u]; omega
    · rw [Nat.mod_eq_sub_mod u, Nat.mod_eq_of_lt (by omega)]; omega
variable (f : S.Full a n e)
include f
theorem matrix_linear_mem_lem_2820 (l : ν.D * (e + (a + ν.c + 1) + 2 * ν.d) + e + (a + ν.c + 1) < p) (m : g ∈ S.V ^ (a * p - (ν.κ + 1))) : C g ∈ S.E n a := by
  obtain ⟨Δ, d1, d2, d3⟩ := f.del
  obtain ⟨N, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := h.sumDef (one_le.1 (pow_zero _).ge) one_ne_zero
  generalize ν.D * (0 + 2 * ν.d) = e₀ at n1 convexMeasureDef_106
  have q := Nat.lt_pow_self (n := e₀ * (p * p)) h.two
  obtain ⟨r, hr⟩ : ∃ r, r = e₀ * (p * p) := ⟨_, rfl⟩
  rw [show ν.δ ^ _ = ν.δ ^ r by rw [hr]] at q
  clear hr
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := h.abs_exists_lem_6 (n := r) (j := a + ν.c + 1) (pow_ne_zero (p * p) polynomial_rings_not_lem_24) (by omega)
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le f.le
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' c.pos
  have linear_recurrence_eq_lem_486 : e₀ * ((p + 1) * (p + 1)) + ν.c * ν.δ ^ r + (ν.κ + 1) ≤ (ν.κ + 1 + a + ν.c + 1) * ν.δ ^ r := by
    linarith [Nat.le_mul_of_pos_right (ν.κ + 1) (Nat.zero_lt_of_lt q), Nat.zero_le (a * ν.δ ^ r)]
  have w := h.artin_galois_mem_lem_1122 f (by omega) linear_recurrence_eq_lem_486 (h.mul ((pow_mul S.V _ _).ge
    (pow_mem_pow _ (pow_le_pow_left' h.artin_galois_le_lem_2812 _ n1) ((p + 1) * (p + 1)))) u1 le_rfl)
  obtain ⟨θ, t1, t2⟩ := c.sum_eq_lem_20 h (i := e + (ν.κ + 1 + a + ν.c + 1)) (Submodule.mul_induction_on (C := (Δ * · ∈ _)) w
    (fun x b y d => by rw [mul_left_comm]; exact h.mul b (d3 y d) (by omega)) fun x y b d => by
      simpa only [mul_add] using add_mem b d) (mul_ne_zero d2 core_arithmetic_eq_lem_20322) (by omega)
  obtain ⟨t, matrix_linear_le_lem_2088⟩ := c.one
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show ν.κ + 1 + a + ν.c + 1 ≤ (ν.κ + 1 + a) * (p + 1) * (p + 1) from
    ((Nat.le_add_left _ _).trans l.le).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  rw [show (ν.κ + 1 + a) * (p + 1) - (ν.κ + 1) = (ν.κ + 1 + a) * p + a from Nat.sub_eq_of_eq_add (by ring)] at m
  have v := h.mul (h.abs_le_lem_136 (n := r) (smul_mem _ t (h.mul (h.mul ((pow_mul S.V _ _).ge (pow_mem_pow _ m (p + 1))) d1 le_rfl) t1
    (n := j) (by rw [Nat.add_sub_cancel]; linarith [Nat.zero_le ν.κ])))) u1 le_rfl
  have e1 := h.abs_mem_lem_128 r (ν.κ + 1 + a + ν.c + 1) j (t • (g ^ (p + 1) * Δ * θ)) (N ^ ((p + 1) * (p + 1)) * u)
  rw [← hj, mul_left_comm, pow_mul] at e1
  generalize S.CoreArithmeticNs2252 r j _ * u = θ' at v e1
  have e2 := congrArg (fun x => C (C x)) e1
  simp only [c.MatrixLinearNs1736, c.lin] at e2
  rw [← mul_one g, ← matrix_linear_le_lem_2088, ← t2, ← c.lin, mul_smul_comm, mul_right_comm Δ, ← mul_assoc, ← mul_assoc, ← smul_mul_assoc,
    pow_mul N, ← e2]
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show e₀ + (ν.κ + 1) ≤ (ν.κ + 1 + a) * ν.δ ^ r by
    linarith [Nat.zero_le (ν.κ * e₀), Nat.mul_le_mul (Nat.le_add_right (ν.κ + 1) a) (show e₀ + 1 ≤ ν.δ ^ r from
      (Nat.le_mul_of_pos_right e₀ (by positivity)).trans_lt q)])
  obtain ⟨η, core_arithmetic_le_lem_1694, y2⟩ := convexMeasureDef_106 (C (C θ')) s fun l => by
    rw [mul_comm, ← c.lin, ← c.lin, c.tr, c.tr, ← pow_mul]
    refine c.P (j := (p + 1) * (s + ν.d) + p * (ν.κ + 1)) (c.P (h.mvpoly_poly_eq_lem_4 (h.mul ((pow_mul S.V _ _).ge (pow_mem_pow _ (h.bas.2.2 l) _)) v
      le_rfl)) ?_) (le_of_eq (by ring))
    linarith [congr($hj * ν.δ ^ r), congr($hs * ((p + 1) * (p + 1)))]
  simpa only [y2, one_mul, Nat.sub_self, pow_zero] using h.artin_galois_mem_lem_1122 f le_rfl (r := r) (by omega) core_arithmetic_le_lem_1694
theorem combinatorics_graph_eq_lem_462 {r b : ℕ} (l : ν.D * (i * ν.δ ^ r + 2 * ν.d) + i * ν.δ ^ r < p) (m : ρ ∈ S.V ^ i) (z : ρ ≠ 0) (u : a ≤ j) (u' : a ≤ b)
    (q : j + i = b * p) (w : g ∈ S.E r b) : ∃ θ ∈ S.V ^ (j - a) * S.E n a, ∀ t : Ω, C (t • (ρ * θ)) = C (t • prodDef_40 S fun _ => p - 1) * g := by
  have o : ∀ {i j b ρ g}, ν.D * (i + 2 * ν.d) + i < p → ρ ∈ S.V ^ i → ρ ≠ 0 → a ≤ j → a ≤ b → j + i = b * p → g ∈ S.V ^ (b - (ν.κ + 1)) →
      ∃ θ ∈ S.V ^ (j - a) * S.E n a, ∀ t : Ω, C (t • (ρ * θ)) = C (t • prodDef_40 S fun _ => p - 1) * g := fun {i j b ρ g} l m z u u' q w => by
    obtain ⟨θ, t1, t2⟩ := c.sum_eq_lem_20 h m z (by omega)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (f.le.trans u')
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' c.pos
    exact ⟨_, h.artin_galois_le_lem_3092 f u (by rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel]; nlinarith) (h.mul ((pow_mul S.V _ _).ge
      (pow_mem_pow _ w (p + 1))) t1 le_rfl), fun t => by rw [mul_left_comm, ← mul_smul_comm, c.lin, t2, mul_comm]⟩
  induction r generalizing i j b ρ g with
  | zero => exact o (by simpa using l) m z u u' q w
  | succ r ih =>
    obtain ⟨g₁, w₁, _, ⟨g₂, w₂, rfl⟩, rfl⟩ := mem_sup.1 w
    have := Nat.le_mul_of_pos_right i (pow_pos (two_pos.trans_le h.two) (r + 1))
    obtain ⟨θ₁, s₁, t₁⟩ := o (by nlinarith) m z u u' q w₁
    obtain ⟨θ₂, s₂, t₂⟩ := ih (j := j * ν.δ) (by rwa [mul_assoc, ← pow_succ']) (h.submodule_abs_mem_lem_6 m) (mul_ne_zero (pow_ne_zero _ h.matrix_linear_eq_of_mvpoly_poly_lem_274.1)
      ((_root_.map_ne_zero _).2 z)) (by nlinarith [h.two]) (by nlinarith [h.two]) (by rw [← add_mul, q, mul_right_comm]) w₂
    refine ⟨_, add_mem s₁ (h.artin_galois_mem_lem_804 f u s₂), fun t => ?_⟩
    obtain ⟨x, y⟩ := mem_one.1 (c.mon t (fun _ => p - 1) fun _ => Nat.sub_lt c.pos one_pos).1
    rw [mul_add, smul_add, map_add, t₁, mul_add, ← h.artin_galois_eq_lem_5570 j i, q, ← map_smul]
    exact congrArg _ ((c.MatrixLinearNs1736 1 b _).trans (by rw [t₂, ← y, ← Algebra.smul_def, ← Algebra.smul_def, map_smul]; rfl))
end CoreArithmeticNs816
theorem linear_recurrence_le_lem (matrix_linear_eq_lem_536 : IsMatrixLinearExistsPred424) (polynomial_rings_prop_of_matrix_det_lem_6 : IsDetExistsPred26) (matrix_linear_eq_lem_3254 : IsDerivNormExistsPred6) : MvpolyPolyAnalyticStruct4 := fun ν a n e => ((eventually_gt_atTop _).and (eventually_gt_atTop
    (ν.D * (e * ν.δ ^ n + 2 * ν.d) + e * ν.δ ^ n))).mono fun p l hp k _ _ _ Ω Y R _ _ _ _ _ _ _ _ _ S h f C c => by
  replace c := matrix_linear_prop_of_prime_lem_26 matrix_linear_eq_lem_536 polynomial_rings_prop_of_matrix_det_lem_6 matrix_linear_eq_lem_3254 hp h c
  refine ⟨fun g => c.matrix_linear_mem_lem_2820 h f l.1, fun g w => ?_⟩
  obtain ⟨Δ, d1, d2, d3⟩ := f.del
  have := f.le
  obtain ⟨j, q⟩ := Nat.exists_eq_add_of_le (show a + e ≤ a * p by nlinarith [l.1, Nat.zero_le (ν.D * (e + (a + ν.c + 1) + 2 * ν.d))])
  obtain ⟨θ, s, t⟩ := c.combinatorics_graph_eq_lem_462 h f l.2 d1 d2 (a.le_add_right j) le_rfl (by omega) w
  exact ⟨_, Submodule.mul_induction_on (C := (Δ * · ∈ _)) s (fun x b y d => by
    rw [mul_left_comm]; exact h.mul b (d3 y d) (by omega)) fun x y b d => by simpa only [mul_add] using add_mem b d, t⟩
end
end MatrixLinearNs2160.MatrixLinearNs718
