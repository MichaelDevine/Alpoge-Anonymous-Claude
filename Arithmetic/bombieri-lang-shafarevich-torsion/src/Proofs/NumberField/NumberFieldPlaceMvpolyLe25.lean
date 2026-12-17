import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace23
import Proofs.NumberField.NumberFieldPlaceDerivationLe
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation17
set_option autoImplicit false

namespace AuxNs6005.AuxNs1258
open Matrix NumberField MvPolynomial aux_sym_10583 AuxNs AuxNs3482 Height Sum aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open Fintype (card)
open Module (finrank)
open aux_sym_10004 (aux_sym_2211 aux_eq_lem_6960 aux_lem_26450 aux_sym_295)
noncomputable section
variable {F : Type} [Field F] [NumberField F]

theorem aux_sym_158 {ι κ : Type} [Fintype ι] [Fintype κ] {a : ι → F} {b : κ → F} (ha : a ≠ 0) (hb : b ≠ 0) {N : ℕ} (hN : 0 < N)
    (hi : ∀ (v : InfinitePlace F) i, ∃ k, v (a i) ≤ N * v (b k)) (hf : ∀ (w : FinitePlace F) i, ∃ k, w (a i) ≤ w (b k)) :
    aux_sym_2211 a ≤ aux_sym_2211 b + 2 * Real.log N := by
  have f : ∀ w : FinitePlace F, ⨆ i, w (a i) ≤ w ((1 : F) ^ 0) * ⨆ i, w (b i) := fun w => by
    rw [pow_zero, map_one, one_mul]
    exact Real.iSup_le (fun i => (hf w i).elim fun k h => h.trans (le_ciSup (f := fun k => w (b k)) (Finite.bddAbove_range _) k))
      (Real.iSup_nonneg fun _ => apply_nonneg _ _)
  have := finrank_log_le_of_number_field_lem_26 (B := Unit) (κ := Empty) ha hb (fun _ => 1) (fun _ => Empty.elim) (fun _ => ⟨one_ne_zero, (·.elim)⟩) 0
    (fun _ _ => by simp [aux_sym_5526]) 0 0 N hN (fun v => ⟨(), by
      rw [pow_zero, map_one, one_mul]
      exact Real.iSup_le (fun i => (hi v i).elim fun k h => h.trans (mul_le_mul_of_nonneg_left
        (le_ciSup (f := fun k => v (b k)) (Finite.bddAbove_range _) k) N.cast_nonneg))
        (mul_nonneg N.cast_nonneg (Real.iSup_nonneg fun _ => apply_nonneg _ _))⟩)
    (fun w => ⟨(), (mul_le_of_le_one_left (Real.iSup_nonneg fun _ => apply_nonneg _ _) (le_of_number_field_place_lem_7 w N)).trans (f w)⟩) ∅ ∅
    (fun _ h => absurd h (Finset.notMem_empty _)) fun w _ => ⟨(), (·.elim), f w⟩
  rw [aux_sym_2211, aux_sym_2211, div_add' _ _ _ (aux_sym_295 F).ne']
  refine div_le_div_of_nonneg_right ?_ (aux_sym_295 F).le
  simp only [Nat.cast_zero, zero_mul, add_zero] at this
  linarith
theorem sum_prod_lem_17 {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] {x : α → ι → F} (h : ∀ a, x a ≠ 0) :
    aux_sym_2211 (fun I : α → ι => ∏ a, x a (I a)) = ∑ a, aux_sym_2211 (x a) := by
  simp only [aux_sym_2211]
  rw [← Finset.sum_div, logHeight_fun_prod_eq (ι := fun _ => ι) h]
theorem aux_sym_10829 {R : Type} [CommRing R] {r m : ℕ} (C : Matrix (Fin m → Fin r) (Fin m → Fin r) R) (w : Fin m → Fin 2 × Fin r → Fin r → R) :
    (C.det ^ 2 ^ m) ^ (2 * r) * (∏ l, ∏ h : Fin 2, (of fun i => w l (h, i)).det) ^ (2 * r) ^ m =
      (∏ H : Fin m → Fin 2, (of fun I : Fin m → Fin r => C *ᵥ fun J => ∏ l, w l (H l, I l) (J l)).det) ^ (2 * r) := by
  have e : (∏ l, ∏ h : Fin 2, (of fun i => w l (h, i)).det) ^ (2 * r) ^ m =
      (∏ H : Fin m → Fin 2, (of fun I J : Fin m → Fin r => ∏ l, w l (H l, I l) (J l)).det) ^ (2 * r) := by
    rw [mul_pow, pow_mul, ← AuxNs5267.AuxNs5165.prod_eq_lem_92, pow_right_comm, pow_mul', ← Finset.prod_pow, ← Finset.prod_pow _ r]
    exact congrArg (· ^ 2) (Finset.prod_congr rfl fun H _ => (AuxNs5267.AuxNs5165.matrix_det_eq_lem m fun l => of fun i => w l (H l, i)).symm)
  rw [e, ← mul_pow, show C.det ^ 2 ^ m = ∏ _H : Fin m → Fin 2, C.det by simp, ← Finset.prod_mul_distrib]
  refine congrArg (· ^ _) (Finset.prod_congr rfl fun H _ => ?_)
  rw [mul_comm, ← det_transpose C, ← det_mul]
  exact congrArg det (Matrix.ext fun I K => by simp [mul_apply, mulVec, dotProduct, mul_comm])
theorem det_lem_24 {r m : ℕ} (hr : 0 < r) (C : Matrix (Fin m → Fin r) (Fin m → Fin r) F) (w : Fin m → Fin 2 × Fin r → Fin r → F)
    (π : Fin m → Equiv.Perm (Fin 2 × Fin r)) (Θ : ℝ) (hC : C.det ≠ 0) (hw : ∀ l h, (of fun i => w l (h, i)).det ≠ 0)
    (hΘ : ∀ i : Fin m → Fin 2 × Fin r, aux_sym_2211 (C *ᵥ fun J => ∏ l, w l (i l) (J l)) ≤ Θ) :
    ∑ l, aux_sym_2211 ![∏ h : Fin 2, (of fun i => w l (h, i)).det, ∏ h : Fin 2, (of fun i => w l (π l (h, i))).det] ≤ 2 * r * (Θ + m * r) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have h0 : ∀ l p, ∃ j, w l p j ≠ 0 := fun l p => not_forall.1 fun e => hw l p.1 (det_eq_zero_of_row_eq_zero p.2 e)
  choose j hj using h0
  obtain ⟨ρ, aux_sym_6612, r1⟩ : ∃ ρ : Fin m → Fin 2 → Equiv.Perm (Fin 2 × Fin r), (∀ l, ρ l 0 = 1) ∧ ∀ l, ρ l 1 = π l :=
    ⟨fun l => ![1, π l], fun _ => rfl, fun _ => rfl⟩
  let d : Fin m → Fin 2 → F := fun l a => ∏ h : Fin 2, (of fun i => w l (ρ l a (h, i))).det
  have d0 : ∀ l, d l 0 ≠ 0 := fun l => Finset.prod_ne_zero_iff.2 fun h _ => by rw [aux_sym_6612]; exact hw l h
  let b : (Fin m → Fin 2 × Fin r) → (Fin m → Fin r) → F := fun i => C *ᵥ fun J => ∏ l, w l (i l) (J l)
  have aux_sym_3389 : ∀ i, b i ≠ 0 := fun i e => Finset.prod_ne_zero_iff.2 (fun l _ => hj l (i l))
    (congrFun (eq_zero_of_mulVec_eq_zero hC e) fun l => j l (i l))
  choose k hk using fun i => Function.ne_iff.1 (aux_sym_3389 i)
  let e : (Fin m → Fin 2) → (Fin m → Fin 2) × (Fin m → Fin r) ≃ (Fin m → Fin 2 × Fin r) := fun A =>
    (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Fin 2) fun _ => Fin r).symm.trans (Equiv.piCongrRight fun l => ρ l (A l))
  let z : (Fin m → Fin 2) → F := fun A => ∏ H, (of fun I => b (e A (H, I))).det
  have aux_sym_6713 := pow_ne_zero (2 * r) (pow_ne_zero (2 ^ m) hC)
  have h3 : (C.det ^ 2 ^ m) ^ (2 * r) • (fun A : Fin m → Fin 2 => ∏ l, d l (A l)) ^ (2 * r) ^ m = z ^ (2 * r) :=
    _root_.funext fun A => aux_sym_10829 C fun l p => w l (ρ l (A l) p)
  have h4 := congrArg aux_sym_2211 h3
  rw [aux_eq_lem_6960 _ aux_sym_6713, aux_lem_26450, aux_lem_26450, sum_prod_lem_17 fun l e => d0 l (congrFun e 0)] at h4
  have h5 := aux_sym_158 (a := z) (b := fun J : _ → _ => ∏ i, b i (J i)) (N := (card (Fin m → Fin r) ^ card (Fin m → Fin r)) ^ card (Fin m → Fin 2))
    (fun q => mul_ne_zero aux_sym_6713 (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => d0 l))
      ((congrFun h3 0).trans (by rw [q]; exact zero_pow (by omega))))
    (fun q => Finset.prod_ne_zero_iff.2 (fun i _ => hk i) (congrFun q k)) (pow_pos (pow_pos Fintype.card_pos _) _)
    (fun v A => by rw [Nat.cast_pow]; exact aux_decl_367 v.1 (card_sum_le_lem_20 v.1) b (e A))
    fun v A => (aux_decl_367 v.1 (aux_decl_1011 v) b (e A)).imp fun J h => h.trans_eq (by rw [one_pow, one_mul]; rfl)
  have aux_sym_10106 := Finset.sum_le_card_nsmul .univ (fun i => aux_sym_2211 (b i)) Θ fun i _ => hΘ i
  rw [sum_prod_lem_17 aux_sym_3389] at h5
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_ofNat, Real.log_pow, mul_pow] at h4 h5 aux_sym_10106
  have r' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h7 := mul_le_mul_of_nonneg_left (aux_sym_6360 r') (by positivity : (0 : ℝ) ≤ 2 ^ m * r ^ m * m)
  refine le_of_eq_of_le (Finset.sum_congr rfl fun l _ => congrArg aux_sym_2211 (_root_.funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))
    (le_of_mul_le_mul_left (h4.trans_le ?_) (by positivity))
  · simp only [d, aux_sym_6612]; rfl
  · simp only [d, r1]; rfl
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
theorem det : auxDef_3486 := fun r m C w π Θ hC hw _ hΘ => by
  rcases r.eq_zero_or_pos with rfl | hr
  · refine (Finset.sum_eq_zero fun l _ => ?_).trans_le (by simp)
    rw [← aux_sym_10840 (ι := Fin 2) 1]
    exact congrArg aux_decl_372 (_root_.funext fun h => by fin_cases h <;> simp)
  obtain ⟨K, C, w, rfl, rfl⟩ : ∃ (K : aux_sym_349) (C' : Matrix _ _ K.F) (w' : Fin m → Fin 2 × Fin r → Fin r → K.F),
      C = C'.map (algebraMap K.F aux_sym_7787) ∧ w = fun l p i => algebraMap K.F aux_sym_7787 (w' l p i) :=
    let x := Sum.elim (fun p : (Fin m → Fin r) × (Fin m → Fin r) => C p.1 p.2) fun p : Fin m × (Fin 2 × Fin r) × Fin r => w p.1 p.2.1 p.2.2
    ⟨.gen x, of fun I J => ⟨_, aux_sym_349.aux_sym_6336 x (inl (I, J))⟩, fun l p i => ⟨_, aux_sym_349.aux_sym_6336 x (inr (l, p, i))⟩, rfl, rfl⟩
  have e : ∀ {ι : Type} [Fintype ι] (x : ι → K.F) y, (∀ i, y i = algebraMap K.F aux_sym_7787 (x i)) → aux_decl_372 y = aux_sym_2211 x := fun x y h =>
    (congrArg aux_decl_372 (_root_.funext h)).trans (aux_eq_lem_7967 K x)
  have d : ∀ l (f : Fin r → Fin 2 × Fin r), (of fun i j => algebraMap K.F aux_sym_7787 (w l (f i) j)).det =
      algebraMap K.F aux_sym_7787 (of fun i => w l (f i)).det := fun l f => ((algebraMap K.F aux_sym_7787).map_det (of fun i => w l (f i))).symm
  refine (Finset.sum_congr rfl fun l _ => e _ _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)).trans_le (det_lem_24 hr C w π Θ
    (fun z => hC (((algebraMap K.F aux_sym_7787).map_det C).symm.trans ((congrArg _ z).trans (map_zero _))))
    (fun l h z => (hw l h).1 ((d l _).trans ((congrArg _ z).trans (map_zero _)))) fun i => (e _ _ fun I => ?_).ge.trans (hΘ i))
  · exact (Finset.prod_congr rfl fun (h : Fin 2) _ => d l fun i => (h, i)).trans (map_prod _ _ .univ).symm
  · exact (Finset.prod_congr rfl fun (h : Fin 2) _ => d l fun i => π l (h, i)).trans (map_prod _ _ .univ).symm
  rw [RingHom.map_mulVec]
  exact congrArg (fun v => (_ *ᵥ v) I) (_root_.funext fun J => (map_prod _ _ _).symm)

section
variable {σ : Type} {g k : ℕ} {P Q : MvPolynomial σ ℤ}
theorem aux_sym_2756 (h : aux_sym_388 g P) (l : g ≤ k) : aux_sym_388 k P := (aux_sym_3452 σ σ g k P P).1 l h
theorem aux_sym_10347 {m : ℤ} (h : m.natAbs ≤ 2 ^ g) : aux_sym_388 g (C m : MvPolynomial σ ℤ) := (aux_sym_3452 σ σ g g 0 0).2.2.2.1 m h
theorem aux_sym_3409 (h : aux_sym_388 g P) (h' : aux_sym_388 k Q) : aux_sym_388 (g + k) (P * Q) := (aux_sym_3452 σ σ g k P Q).2.2.2.2.2.2.1 h h'
theorem aux_decl_29 (h : aux_sym_388 g P) : ∀ i, aux_sym_388 (g * i) (P ^ i)
  | 0 => (pow_zero P).symm ▸ aux_sym_10347 (m := 1) le_rfl
  | i + 1 => (pow_succ P i).symm ▸ aux_sym_3409 (aux_decl_29 h i) h
theorem aux_sym_151 {f : ℕ → MvPolynomial σ ℤ} : ∀ n, (∀ i < n, aux_sym_388 g (f i)) → aux_sym_388 (g + n) (∑ i ∈ .range n, f i)
  | 0, _ => (aux_sym_3452 σ σ g 0 0 0).2.1
  | n + 1, h => (Finset.sum_range_succ f n).symm ▸ (aux_sym_3452 σ σ (g + n) 0 _ _).2.2.2.2.2.1 (aux_sym_151 n fun i l => h i (by omega))
    (aux_sym_2756 (h n (by omega)) (by omega))
theorem aux_sym_10261 {p : Polynomial ℤ} {n : ℕ} (h : aux_sym_388 g P) (d : p.natDegree ≤ n) (c : ∀ i, (p.coeff i).natAbs ≤ 2 ^ k) :
    aux_sym_388 (k + g * n + (n + 1)) (Polynomial.aeval P p) := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le d)]
  exact aux_sym_151 _ fun i l => (smul_eq_C_mul (P ^ i) (p.coeff i)).symm ▸ aux_sym_3409 (aux_sym_10347 (c i)) (aux_sym_2756 (aux_decl_29 h i) (Nat.mul_le_mul_left _ (by omega)))
end
theorem aux_sym_8738 (g : ℕ) : ∃ E : ℕ → ℕ, E (T 4 g) ≤ T 18 g ∧ AuxNs395.AuxNs5905 E := by
  refine ⟨_, ?_, aux_decl_310⟩
  refine aux_decl_769 14 4 ?_
  generalize T 4 g = R
  have a : Le 6 R (((R + 1) ^ 3 + 1) ^ 5) := ((((Le.aux_decl_256 (j := 0) le_rfl).add Le.aux_sym_373).pow Le.aux_sym_373).add Le.aux_sym_373).pow Le.aux_sym_373
  have b : Le 6 R (10 ^ 15) := Le.pow (j := 4) Le.aux_sym_373 Le.aux_sym_373
  have c := b.mul a
  generalize 10 ^ 15 * ((R + 1) ^ 3 + 1) ^ 5 = Z at c ⊢
  exact (Le.pow Le.aux_sym_373 (Le.pow Le.aux_sym_373 (Le.pow Le.aux_sym_373 c))).add Le.aux_sym_373
attribute [local irreducible] T in
theorem aux_decl_774 : numberFieldMvpolyDetDef := fun E Λ B _ _ _ _ n g mu y u H c ⟨d, dl, N, aux_sym_3759, aux_sym_4506, hm⟩ bu H0 hy ne v j aux_sym_6589 hj α β => by
  classical
  have n0 : (N : E) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_3759.ne'
  have n1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 aux_sym_3759
  have aux_sym_8466 : ∀ p : InfinitePlace E, p N = N := fun p => by rw [← p.norm_embedding_eq]; simp
  have aux_sym_10539 : ∀ l (p : InfinitePlace E), p (N * mu l) ≤ (N * N : ℕ) := fun l p => by
    rw [map_mul, aux_sym_8466, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left ((hm l).2 p) N.cast_nonneg
  choose P p1 p2 aux_sym_838 aux_sym_2364 using fun l => aux_decl_558 d (mul_pos aux_sym_3759 aux_sym_3759) (hm l).1 (aux_sym_10539 l)
  obtain ⟨𝓔, hE, aux_sym_9137⟩ := aux_sym_8738 g
  obtain ⟨x, hx⟩ : ∃ x, x = Sum.elim y mu := ⟨_, rfl⟩
  have G : ∀ {a} j, a ≤ g → Le j (T 0 g) a := fun _ h => .aux_decl_256 (aux_sym_8093 0 h)
  obtain ⟨ρ, aux_sym_6612, r1, t, r2, aux_sym_1252⟩ : ∃ ρ : Λ → MvPolynomial (Fin n ⊕ Λ) ℤ, (∀ l, aux_sym_388 (T 4 g) (ρ l)) ∧ (∀ l, aeval x (ρ l) = 0) ∧
      ∃ t : Λ → E, (∀ l, t l ≠ 0) ∧ ∀ l o, aeval x (pderiv o (ρ l)) = if inr l = o then t l else 0 := by
    have q : ∀ l, aeval x (C (N : ℤ) * X (inr l) : MvPolynomial (Fin n ⊕ Λ) ℤ) = N * mu l := fun l => by simp [hx]
    refine ⟨fun l => Polynomial.aeval (C (N : ℤ) * X (inr l)) (P l), fun l => aux_sym_2756 (aux_sym_10261 (aux_sym_3409 (aux_sym_10347 (g := g) (aux_sym_4506.trans Nat.lt_two_pow_self.le))
      ((aux_sym_3452 _ Λ 0 0 0 0).2.2.1 _)) (p1 l) fun i => (p2 l i).trans (Nat.pow_le_pow_right two_pos (?_ : _ ≤ (N * N + 1) * g))) (le_trans ?_
        (aux_decl_769 4 0 ((((G 0 aux_sym_4506).mul (G 0 aux_sym_4506)).add ((G 0 le_rfl).add (.aux_sym_373 (a := 4)))).mul (.mono ((G 0 le_rfl).add (.aux_sym_373 (a := 1))))).mono)),
      fun l => (Polynomial.aeval_algHom_apply _ _ _).symm.trans ((q l).symm ▸ aux_sym_838 l), _, fun l => mul_ne_zero (aux_sym_2364 l) n0, fun l o => ?_⟩
    · exact (add_one_mul _ _).ge
    · nlinarith [Nat.zero_le (N * N)]
    rw [aux_sym_1508, q, pderiv_C_mul, pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  rw [← hx] at aux_sym_6589 hj
  obtain rfl : (fun b => matrixDetDef_2 (fun k : B × Fin n => v k.1 k.2) (fun s k => aeval x (pderiv (inl s) (u k.1 k.2))) fun i => (b, i)) = j :=
    _root_.funext fun b => (hj b).2.symm
  have cs : card (Fin n ⊕ Λ) ≤ g := by rw [Fintype.card_sum, Fintype.card_fin]; omega
  refine ((aux_sym_9137 (T 4 g) _ Λ (B × Fin n) ρ (fun k => u k.1 k.2) (fun _ => 1) (by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact aux_decl_769 2 0 ((G 1 cs).add ((G 0 (by omega)).mul (G 0 (by omega)))))
    (fun i => aux_sym_2756 (aux_sym_6612 i) (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
    (fun k => ⟨aux_sym_2756 (bu _ _) (aux_le_lem_4708 4 g), aux_sym_10347 (m := 1) Nat.one_le_two_pow⟩) E x
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) 0) (fun k => v k.1 k.2) (fun s k => aeval x (pderiv (inl s) (u k.1 k.2))) ⟨r1, by
      rw [show (Matrix.of fun i j => aeval x (pderiv (inr j) (ρ i))) = .diagonal t from
        Matrix.ext fun i j => by simp [aux_sym_1252, diagonal_apply], det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => r2 i, fun _ _ => rfl, fun s i => by simp [Fintype.sum_sum_type, aux_sym_1252]⟩
    (fun k => by simp [aux_sym_6589]) fun s k => by simp [Fintype.sum_sum_type]).resolve_left
      (fun ⟨Q, q0, aux_sym_1323, aux_sym_1492⟩ => ne ⟨Q, q0, aux_sym_2756 aux_sym_1323 (aux_decl_548 hE), by rwa [hx] at aux_sym_1492⟩) (fun w i => (α w, i)) (fun w i => (β w, i))
      (fun _ => (hj _).1) fun _ => (hj _).1).trans ?_
  have d0 := aux_sym_295 E
  have h1 := Finset.sum_le_card_nsmul .univ (fun l => logHeight₁ (x l)) (finrank ℚ E * (H + (N * N : ℕ))) fun l _ => by
    rw [logHeight₁_eq_logHeight, logHeight_swap, hx]
    refine (div_le_iff₀' d0).1 ?_
    rcases l with i | l
    · exact (hy i).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have := aux_sym_158 (a := (N : E) • ![1, mu l]) (b := (1 : Unit → E)) (fun z => n0 ((mul_one _).symm.trans (congrFun z 0))) one_ne_zero
      (mul_pos aux_sym_3759 aux_sym_3759) (fun p => Fin.forall_fin_two.2 ⟨⟨(), by simp [aux_sym_8466, aux_sym_3759, n1]⟩, (), by simpa using aux_sym_10539 l p⟩)
      fun p => Fin.forall_fin_two.2 ⟨⟨(), by simpa using le_of_number_field_place_lem_7 p N⟩, (), by simpa using aux_sym_3266 p (hm l).1⟩
    rw [aux_eq_lem_6960 _ n0, aux_sym_2211.eq_1 1, logHeight_one, zero_div] at this
    exact this.trans (add_le_add H0 (aux_sym_6360 (Nat.cast_pos.2 (mul_pos aux_sym_3759 aux_sym_3759))))
  have h2 : N * N + 𝓔 (T 4 g) * (𝓔 (T 4 g)).factorial * 3 * (g + g) ≤ T 30 g :=
    have a : ∀ {a} j, a ≤ g → Le j (T 18 g) a := fun _ h => .aux_decl_256 (aux_sym_8093 18 h)
    aux_decl_769 6 18 (((a 4 aux_sym_4506).mul (a 4 aux_sym_4506)).add ((((Le.aux_decl_256 hE).mul (Le.aux_decl_256 hE).aux_lem_357).mul .aux_sym_373).mul ((a 3 le_rfl).add (a 3 le_rfl))))
  refine le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ((AuxNs3482.B.AuxNs3591.aux_sym_7575 _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (Nat.cast_le.2 d) dl) (Nat.cast_nonneg _))) d0.le)) ((mul_add _ (H + (N * N : ℕ)) _).ge.trans
      (mul_le_mul_of_nonneg_left ((add_assoc _ _ _).trans_le (add_le_add le_rfl (by exact_mod_cast h2))) d0.le))
  rw [one_div_mul_eq_div, div_le_iff₀' (by positivity), ← Nat.cast_succ, ← nsmul_eq_mul]
  exact h1.trans (nsmul_le_nsmul_left (by positivity) ((aux_sym_8093 4 cs).trans (Nat.le_succ _)))

end
end AuxNs6005.AuxNs1258
