module
public import Proofs.NumberField.NumberFieldMvpolyPolyDefs
public import Proofs.MvPolynomial.MvpolyPolyMatrix9

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs5910.NumberFieldMvpolyNs24
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.aux_sym_6479 (aux_sym_5179)
open Fintype (card)

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}

omit [Fintype σ] [DecidableEq σ] in
theorem sum_eq_of_mvpoly_poly_lem_4 {S : Type} [Field S] (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    ∃ D : γ ⊕ Fin s → S, ∀ z, 𝒮.AuxNs336 c t ϑ z f = ∑ k, z k * D k := by
  refine ⟨fun k => mvpolyPolyEvalDef_14 c t ϑ (f.sum fun n b => Polynomial.monomial n (pderiv k b)) -
    mvpolyPolyEvalDef_14 c t ϑ (Polynomial.derivative f) * mvpolyPolyEvalDef_14 c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b)) /
      mvpolyPolyEvalDef_14 c t ϑ (Polynomial.derivative 𝒮.W), fun z => ?_⟩
  simp only [AuxNs1544.AuxNs336, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem sum_eq_lem_185 {S : Type} [Field S] (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (l : σ ⊕ Fin r) : ∃ L : γ ⊕ Fin s → S, ∀ z, 𝒮.auxDef_7086 c t ϑ z l = ∑ k, z k * L k := by
  obtain ⟨D, hD⟩ := sum_eq_of_mvpoly_poly_lem_4 𝒮 c t ϑ (𝒮.A l)
  obtain ⟨D', hD'⟩ := sum_eq_of_mvpoly_poly_lem_4 𝒮 c t ϑ 𝒮.B
  refine ⟨fun k => D k / mvpolyPolyEvalDef_14 c t ϑ (𝒮.A l) - D' k / mvpolyPolyEvalDef_14 c t ϑ 𝒮.B, fun z => ?_⟩
  simp only [AuxNs1544.auxDef_7086, hD, hD', Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem sum_eq_lem_781 {S : Type} [CommRing S] (L : γ ⊕ Fin s → S) (u : γ → S) (y : Fin s → S) :
    ∑ k, Sum.elim u y k * L k = ∑ k, u k * L (.inl k) + ∑ j, y j * L (.inr j) := by
  rw [Fintype.sum_sum_type]; rfl

theorem lt_of_option_lem_10 (w : Option Nat.Primes) {q : ℚ} (hq : q ≠ 0) : 0 < aux_sym_5179 w q := by
  rcases w with _ | p
  · simpa [aux_sym_5179] using hq
  · have : Fact p.1.Prime := ⟨p.2⟩
    simp only [aux_sym_5179, Option.elim]
    exact_mod_cast lt_of_le_of_ne (padicNorm.nonneg q) (padicNorm.nonzero hq).symm

theorem eq_zero_of_option_lem_4 (w : Option Nat.Primes) : aux_sym_5179 w 0 = 0 := by
  rcases w with _ | p <;> simp [aux_sym_5179]

theorem of_mvpoly_matrix_lem_2 (𝓛 : AuxNs455 σ r) (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (h_step_31185 : 𝓛.aux_sym_6738 x V A) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
    (hρ : ∀ i, 𝓛.ρ i = rename .inr (ρ i)) (𝒮 : AuxNs1544 γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : ℚ)
    (h_step_40667 : 𝒮.aux_sym_271 c (fun i => x (.inl (𝓛.e i))) ϑ = x)
    (hA : ∀ j l, 𝒮.auxDef_7086 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l)
    (z' : Fin (card σ) → γ → ℤ) (m₀ m₁ : ℕ) (h0 : 0 < m₀) (h1 : 0 < m₁) (Λ : ℝ) (hΛ : Real.log (m₀ * m₁) ≤ Λ)
    (h_step_26873 : 𝒮.aux_decl_392 c (fun i => x (.inl (𝓛.e i))) ϑ fun b k => (z' b k : ℚ))
    (hdir : ∀ b, 𝒮.mvpolyAevalSumDef_11 ρ c (fun i => x (.inl (𝓛.e i))) ϑ (fun k => z' b k) ∧ ∀ w I v,
        𝒮.aux_sym_14 c (fun i => x (.inl (𝓛.e i))) ϑ I ≠ 0 →
        (∀ I', aux_sym_5179 w (𝒮.aux_sym_14 c (fun i => x (.inl (𝓛.e i))) ϑ I') ≤
          aux_sym_5179 w (𝒮.aux_sym_14 c (fun i => x (.inl (𝓛.e i))) ϑ I)) →
        (∀ j, 𝒮.auxDef_7086 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim (fun k => z' b k) v) (I j) = 0) → ∀ l,
          aux_sym_5179 w (m₀ * 𝒮.auxDef_7086 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim (fun k => z' b k) v) l) ≤
            w.elim (m₀ * m₁ : ℝ) fun _ => 1) :
    𝓛.AuxNs285 x A (fun b l => x l * 𝒮.auxDef_7086 c (fun i => x (.inl (𝓛.e i))) ϑ
      (Sum.elim (fun k => (z' b k : ℚ)) 0) l) Λ := by
  set t : Fin 𝓛.s → ℚ := fun i => x (.inl (𝓛.e i)) with ht
  choose L hL using fun l => sum_eq_lem_185 𝒮 c t ϑ l
  have hx := h_step_31185.ne_zero
  have h_step_42221 : ∀ j l, A j l = x l * L l (.inr j) := by
    intro j l
    have h := hA j l
    rw [hL, sum_eq_lem_781] at h
    simp [Pi.single_apply] at h
    rw [h, mul_div_cancel₀ _ (hx l)]
  have hsplit : ∀ (b : Fin (card σ)) (y : Fin 𝓛.s → ℚ) l,
      x l * 𝒮.auxDef_7086 c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) 0) l + Matrix.vecMul y A l =
        x l * 𝒮.auxDef_7086 c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) y) l := by
    intro b y l
    simp only [Matrix.vecMul, dotProduct, hL, sum_eq_lem_781, h_step_42221, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, mul_add]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h_step_19501 : ∀ I, 𝒮.aux_sym_14 c t ϑ I = (∏ i, (x (I i))⁻¹) * (A.submatrix id I).det := by
    intro I
    rw [← Matrix.det_mul_row]
    simp only [AuxNs1544.aux_sym_14]
    congr 1
    ext j i
    simp [hA, Matrix.submatrix, div_eq_inv_mul]
  have hI₀ : 𝒮.aux_sym_14 c t ϑ (fun i => .inl (𝓛.e i)) ≠ 0 := by
    have aux_sym_3753 : A.submatrix id (fun i => .inl (𝓛.e i)) = 1 := by
      ext j i
      simp [Matrix.one_apply, h_step_31185.aux_sym_1516]
    rw [h_step_19501, aux_sym_3753, Matrix.det_one, mul_one]
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)
  refine ⟨fun b i => ?_, fun aux_sym_529 => ?_, m₀, m₁, h0, h1, hΛ, fun w => ?_⟩
  · have h := (hdir b).1 i
    simp only [h_step_40667] at h
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hρ i, pderiv_rename Sum.inr_injective]
    simp [aux_sym_5167.V.aux_sym_636, eval₂_rename, aeval_def, algebraMap_int_eq]
  · obtain ⟨y, y', h_step_17688⟩ := h_step_26873 fun i => aux_sym_529 i / x (.inl i)
    refine ⟨y, y', fun i => ?_⟩
    have h := h_step_17688 i
    rw [hL, sum_eq_lem_781, div_eq_iff (hx _)] at h
    rw [h]
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, hL, sum_eq_lem_781, h_step_42221, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_mul,
      Finset.mul_sum, add_mul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
  · obtain ⟨I, -, h_step_36687⟩ := Finset.exists_max_image Finset.univ (fun I => aux_sym_5179 w (𝒮.aux_sym_14 c t ϑ I))
      ⟨_, Finset.mem_univ (fun i => Sum.inl (𝓛.e i))⟩
    have hI : 𝒮.aux_sym_14 c t ϑ I ≠ 0 := by
      intro aux_sym_6647
      have h := h_step_36687 _ (Finset.mem_univ (fun i => .inl (𝓛.e i)))
      simp only [aux_sym_6647, eq_zero_of_option_lem_4] at h
      exact absurd h (not_le.2 (lt_of_option_lem_10 w hI₀))
    refine ⟨I, fun aux_sym_6395 => hI (by rw [h_step_19501, aux_sym_6395, mul_zero]), fun b y aux_sym_6647 l => ?_⟩
    have key := (hdir b).2 w I y hI (fun I' => h_step_36687 I' (Finset.mem_univ _)) (fun j => ?_) l
    · simp only [Pi.add_apply] at key ⊢
      rwa [hsplit, mul_div_cancel_left₀ _ (hx l)]
    · have h := aux_sym_6647 j
      simp only [Pi.add_apply] at h
      rw [hsplit] at h
      exact (mul_eq_zero.1 h).resolve_left (hx _)

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs5910.NumberFieldMvpolyNs24
