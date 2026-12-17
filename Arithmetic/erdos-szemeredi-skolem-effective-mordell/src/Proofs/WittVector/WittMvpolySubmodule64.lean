module
public import Proofs.WittVector.WittMvpolyPoly42

public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem aux_lem_27466 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P)
    (hg : g ≤ g') : aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem AuxNs385.aux_lem_24560 {ι : Type} [Fintype ι] [DecidableEq ι] {𝒟 : AuxNs385 ι}
    {g g' : ℕ} (h : 𝒟.AuxNs302 g) (hg : g ≤ g') : 𝒟.AuxNs302 g' where
  card_le := h.card_le.trans hg
  bounded l := ⟨(h.bounded l).1.trans hg, fun k => aux_lem_27466 ((h.bounded l).2 k) hg⟩
  pos := h.pos
  fld_2385 := aux_lem_27466 h.fld_2385 hg
  fld_1629 := h.fld_1629
  fld_1977 := h.fld_1977

private theorem aux_le_lem_8089 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (x : ℕ) : 11 * x + 2 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  rcases x with _ | x
  · norm_num
  · have h3 : 11 * (x + 1) + 2 ≤ (x + 1 + 2) ^ 3 := by
      ring_nf
      nlinarith [Nat.zero_le (x ^ 3), Nat.zero_le (x ^ 2)]
    exact h3.trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem aux_le_lem_4950 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem aux_le_lem_2440 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  refine monotone_nat_of_le_succ (f := fun n => G^[n] b) (fun n => ?_) h
  rw [Function.iterate_succ_apply']
  exact aux_le_lem_4950 hG _

private theorem aux_le_lem_481 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : 9 * G g + 2 ≤ G' g :=
  calc 9 * G g + 2 ≤ 11 * G g + 2 := by omega
    _ ≤ G^[2] g := aux_le_lem_8089 hL.1          _
    _ ≤ G^[99] g := aux_le_lem_2440 hL.1         (by norm_num) g
    _ ≤ G' g := hL.2 g

private theorem aux_le_lem_2412 {G G' : ℕ → ℕ} (hL : Lift G G') (g a : ℕ) :
    G ((g + 1) * (a + 1)) + (G ((g + 1) * (a + 1)) + (9 * G g + 2)) ≤ G' (g + a) := by
  have hg : G g ≤ G ((g + 1) * (a + 1)) := hL.1.1 (by nlinarith)
  have h1 : (g + 1) * (a + 1) ≤ G (g + a) :=
    calc (g + 1) * (a + 1) ≤ (g + a + 2) ^ 2 := by nlinarith
      _ ≤ (g + a + 2) ^ (g + a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G (g + a) := hL.1.2 _
  calc _ ≤ 11 * G ((g + 1) * (a + 1)) + 2 := by omega
    _ ≤ G (G ((g + 1) * (a + 1))) := aux_le_lem_8089     hL.1 _
    _ ≤ G^[3] (g + a) := hL.1.1 (hL.1.1 h1)
    _ ≤ G^[99] (g + a) := aux_le_lem_2440 hL.1           (by norm_num) _
    _ ≤ G' (g + a) := hL.2 _

private theorem le_of_prime_lem_28 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {κ : Type}
    {dep : κ → ℕ} {ω : κ → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : submoduleDef_45 p dep K ω γ ≤ submoduleDef_45 p dep K ω γ' :=
  fun _ hQ => (aux_sym_6919 (p := p)).2 fun a ha => ((aux_sym_6919 (p := p)).1 hQ a ha).trans h

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι : Type}

private theorem eq_of_mvpoly_lem_37 (hC : mvpolyPrimeCoeffDef_20) (f : MvPolynomial ι ℤ) (n : ℕ) :
    aux_sym_9980 p K (f ^ n) = aux_sym_9980 p K f ^ n := by
  rw [(hC p K ι (f ^ n)).2.1, (hC p K ι f).2.1, map_pow, map_pow]

private theorem coeff_aeval_eq_of_mvpoly_lem_20 (hC : mvpolyPrimeCoeffDef_20) (x : aux_sym_3628 p ι K) (f : MvPolynomial ι ℤ) :
    ev K _ x (aux_sym_9980 p K f) = (aeval x f).coeff 0 ^ p := by
  rw [aux_sym_9980, map_pow, (hC p K ι f).2.2 K x 0 two_pos]

private theorem aux_mem_lem_692 (hC : mvpolyPrimeCoeffDef_20) (u : ι) :
    aux_sym_9980 p K (X u) ∈ submoduleDef_45 p (fun _ : ι => 2) K 1 1 := by
  have h0 := ((hC p K ι (X u)).1 1 1 1 (totalDegree_X u).le zero_le_one fun _ => le_rfl).1
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simpa [aux_sym_9980, hp] using aux_mem_lem_1507 h0 p

theorem aux_lem_21215 : AuxNs5804 := by
  intro hC hRS G G' hL h_step_44574 hN ι _ _ 𝒟 g hg
  obtain ⟨hS, hrel, h_step_4656, -⟩ := h_step_44574 ι 𝒟 g hg
  refine ⟨9 * G g + 2, aux_le_lem_481 hL g, fun a => ?_⟩
  obtain ⟨e, he, hNF⟩ := hN ι 𝒟 ((g + 1) * (a + 1)) (AuxNs385.aux_lem_24560 hg (by nlinarith))
  refine ⟨e, G ((g + 1) * (a + 1)) + (9 * G g + 2),
    (Nat.add_le_add_right he _).trans (aux_le_lem_2412 hL g a),
    fun p _ K _ _ _ hp u τ t₀ γ P R x₀ hτ h_step_14665 hP hR hV hx₀ aux_sym_8036 => ?_⟩
  have h_step_46024 : ∀ x : aux_sym_3628 p ι K, wittMvpolyPrimeDef_5 (Set.range 𝒟.rel) 𝒟.E x →
      wittMvpolyPrimeDef_5 (Set.range 𝒟.rel) 𝒟.aux_sym_211 x := by
    rintro x ⟨hx, hxE⟩
    obtain ⟨q, hq⟩ := hg.fld_1629
    refine ⟨hx, fun h0 => hxE ?_⟩
    rw [hq, map_mul, WittVector.mul_coeff_zero, h0, zero_mul]
  have hx₁ := h_step_46024 x₀ hx₀
  have h_step_42397 : (wittMvpolyAevalDef_2 p K 𝒟.aux_sym_211).coeff 0 ≠ 0 := fun h => hx₁.2 (by
    rw [← (hC p K ι 𝒟.aux_sym_211).2.2 K x₀ 0 two_pos, h, map_zero])
  obtain ⟨𝒯, hT⟩ := hRS ι _ 𝒟.rel 𝒟.aux_sym_211 (G g) hS (fun l => (hrel l).1) h_step_4656.1 p K hp h_step_42397
  have h_step_30175 : ((a * g : ℕ) : ℝ) ≤ G ((g + 1) * (a + 1)) := by
    exact_mod_cast (by nlinarith : a * g ≤ (g + 1) * (a + 1)).trans (aux_le_lem_4950 hL.1 _)
  have aux_sym_8921 : ∀ Q ∈ submoduleDef_45 p (fun _ : ι => 2) K 1 g,
      𝒯 (Q ^ a) ∈ submoduleDef_45 p _ K 1 ((G ((g + 1) * (a + 1)) + (9 * G g + 2) : ℕ) : ℝ) := by
    intro Q hQ
    refine le_of_prime_lem_28 p K ?_
      (hT.degree 1 1 _ zero_le_one (fun _ => by simp) _ (aux_mem_lem_1507 hQ a))
    push_cast at h_step_30175 ⊢
    linarith
  have hu := aux_mem_lem_692 p K hC u
  have hA : P ^ a - aux_sym_9980 p K (X u) ^ a * R ^ a ∈
      submoduleDef_45 p (fun _ : ι => 2) K 1 ((g + 1) * (a + 1) : ℕ) := by
    refine Submodule.sub_mem _ (le_of_prime_lem_28 p K ?_ (aux_mem_lem_1507 hP a))
      (le_of_prime_lem_28 p K ?_ (aux_sym_3570 (aux_mem_lem_1507 hu a) (aux_mem_lem_1507 hR a)))
    · push_cast
      nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    · push_cast
      nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have h_step_12634 := hT.null _ _ (hNF p K _ hA fun x hx => by
    rw [map_sub, map_mul, map_pow, map_pow, map_pow, coeff_aeval_eq_of_mvpoly_lem_20 p K hC, aeval_X, hV x hx, mul_pow,
      sub_self])
  have key : 𝒯 (aux_sym_9980 p K 𝒟.E ^ e * (P ^ a - aux_sym_9980 p K (X u) ^ a * R ^ a)) =
      aux_sym_9980 p K 𝒟.E ^ e * (𝒯 (P ^ a) - aux_sym_9980 p K (X u) ^ a * 𝒯 (R ^ a)) := by
    rw [← eq_of_mvpoly_lem_37 p K hC 𝒟.E e, hT.fld_2409, map_sub, ← eq_of_mvpoly_lem_37 p K hC (X u) a, hT.fld_2409]
  refine ⟨𝒯 (P ^ a), 𝒯 (R ^ a), hT.degree τ t₀ _ ((hτ u).1.trans (hτ u).2) hτ _ (aux_mem_lem_1507 h_step_14665 a),
    aux_sym_8921 P hP, aux_sym_8921 R hR, key ▸ h_step_12634, ?_⟩
  rw [hT.value x₀ hx₁, map_pow]
  exact mul_ne_zero (pow_ne_zero _ hx₁.2) (pow_ne_zero _ aux_sym_8036)

end aux_sym_5167.aux_sym_3096.aux_sym_7037
