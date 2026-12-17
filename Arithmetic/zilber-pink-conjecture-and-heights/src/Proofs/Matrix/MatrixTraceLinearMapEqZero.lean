import Proofs.Matrix.MatrixRingHomComplex19
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.AuxNs6879
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ aux_sym_2771 : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}
  {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ} {B : ℕ → Matrix ι ρ ℤ} {C : ℕ → Matrix ρ ρ ℤ}

theorem complex_eq_zero_of_matrix_lem_2 (D : aux_sym_2482 Ω χ J Θ) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω) : ∃ e : ι → ℤ,
    ((∀ m, χ (γ *ᵥ m) = χ m) → e = 0) ∧ ∀ m, χ (γ *ᵥ m) * χ m = ex (aux_sym_165 Ω (aux_sym_7755 m) ((2 : ℂ)⁻¹ • aux_sym_7755 e)) := by
  classical
  have n0 : ∀ m, χ m ≠ 0 := fun m => left_ne_zero_of_mul_eq_one (D.aux_sym_6061 m)
  let a : ι → ℤ := fun i => if χ (γ *ᵥ Pi.single i 1) * χ (Pi.single i 1) = 1 then 0 else 1
  refine ⟨(-Ω) *ᵥ a, fun h => ?_, fun m => ?_⟩
  · rw [show a = 0 from funext fun i => if_pos (by rw [h, D.aux_sym_6061]), mulVec_zero]
  rw [← eq_of_matrix_lem_315, ← mulVec_smul, D.form.aux_decl_343]
  refine eq_of_complex_lem_355 (φ := fun m => χ (γ *ᵥ m) * χ m) (fun m => mul_ne_zero (n0 _) (n0 _)) (fun x z => ?_) (fun i => ?_) m
  · obtain ⟨n, hn⟩ := eq_of_matrix_complex_lem_115 Ω (aux_mem_lem_2402 x) (aux_mem_lem_2402 z)
    have h1 := D.aux_eq_lem_7460 (γ *ᵥ x) (γ *ᵥ z)
    rw [← eq_of_matrix_lem_315, ← eq_of_matrix_lem_315, eq_of_matrix_complex_lem_173, ← eq_of_matrix_lem_410, ← map_mul, ← map_mul, hγ, ← aux_sym_165, ← mulVec_add] at h1
    rw [mul_mul_mul_comm, h1, D.aux_eq_lem_7460 x z, mul_mul_mul_comm, ← aux_lem_32162, add_halves, hn, aux_lem_5761, one_mul]
  · simp only [a, Pi.smul_apply, aux_eq_lem_4516]
    split_ifs with h
    · simp [h, aux_eq_lem_5043, -mulVec_single]
    · rw [(mul_self_eq_one_iff.1 (by rw [mul_mul_mul_comm, D.aux_sym_6061, D.aux_sym_6061, one_mul])).resolve_left h, ex, ← exp_pi_mul_I]
      congr 1; simp; ring
theorem complex_ne_zero_of_matrix_lem_3 (D : aux_sym_2482 Ω χ J Θ) (D' : aux_sym_2482 Ω χ J' aux_sym_2771) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω)
    (aux_sym_5952 : aux_sym_1372 γ * J = J' * aux_sym_1372 γ) {x : ι → ℂ} (hx : ∀ m, χ (γ *ᵥ m) * χ m = ex (aux_sym_165 Ω (aux_sym_7755 m) x)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, aux_sym_2771 (aux_sym_9701 γ *ᵥ y) = c * L Ω x Θ y := by
  have F := D.form
  have ha : (aux_sym_9701 γ)ᵀ * aux_sym_9701 Ω * aux_sym_9701 γ = aux_sym_9701 Ω := by rw [← eq_of_matrix_lem_410, ← map_mul, ← map_mul, hγ]
  have hl : ∀ m, L Ω (aux_sym_7755 m) (fun y => aux_sym_2771 (aux_sym_9701 γ *ᵥ y)) = χ (γ *ᵥ m) • fun y => aux_sym_2771 (aux_sym_9701 γ *ᵥ y) := fun m =>
    funext fun y => by rw [eq_of_matrix_complex_lem_94 ha, eq_of_matrix_lem_315, D'.law]; rfl
  obtain ⟨c, hc⟩ := D.uniq _ (mem_of_matrix_complex_lem_19 F (mem_of_matrix_complex_lem_15 ha (by rw [← aux_eq_lem_13068, ← map_mul, ← map_mul, aux_sym_5952]) D'.aux_sym_5811) (-x)) fun m => by
    refine smul_right_injective _ (left_ne_zero_of_mul_eq_one (D.aux_sym_6061 (γ *ᵥ m))) ?_
    refine smul_right_injective _ (left_ne_zero_of_mul_eq_one (D.aux_sym_6061 m)) ?_
    change _ • _ • _ = _ • _ • _
    rw [smul_comm (χ (γ *ᵥ m)) (χ m), ← map_smul (L Ω (-x)), ← hl, eq_of_matrix_complex_lem_171 F, eq_of_matrix_complex_lem_171 F, add_comm (-x)]
    simp only [smul_smul, ← mul_assoc, D.aux_sym_6061, one_mul]
    rw [mul_comm (χ m), hx, ← aux_lem_32162, ← neg_one_smul ℂ x, aux_eq_lem_3684, aux_eq_lem_3091]
    congr 2; linear_combination (1 / 2) * F.aux_lem_290 x (aux_sym_7755 m)
  have e := congrArg (L Ω x) hc
  rw [eq_of_matrix_complex_lem_171 F, add_neg_cancel, eq_of_matrix_complex_lem_135, ← neg_one_smul ℂ x, aux_eq_lem_3091, F.self, mul_zero, zero_div, aux_eq_lem_5043, one_smul, map_smul] at e
  refine ⟨c, fun h => D'.ne (funext fun y => ?_), congrFun e⟩
  simpa [h, (aux_lem_970 F ha).2, -mul_neg] using congrFun e ((-(aux_sym_9701 Ω * (aux_sym_9701 γ)ᵀ * aux_sym_9701 Ω)) *ᵥ y)
omit [DecidableEq ρ] in
theorem aux_sym_3872.pull {ρ' : Type} [Fintype ρ'] (l : aux_sym_3872 Ω σ Θ aux_sym_2771 u κ v v' s s' B C) (μ : Matrix ρ ρ' ℤ) :
    aux_sym_3872 Ω σ Θ aux_sym_2771 u κ (v * aux_sym_7331 μ) (v' * aux_sym_7331 μ) ((aux_sym_7331 μ)ᵀ * s * aux_sym_7331 μ) ((aux_sym_7331 μ)ᵀ * s' * aux_sym_7331 μ) (fun K => B K * μ)
      fun K => μᵀ * C K * μ := fun N K a b m hm => by
  have d : ∀ X : Matrix ρ ρ ℂ, m ⬝ᵥ ((aux_sym_7331 μ)ᵀ * X * aux_sym_7331 μ) *ᵥ m = (aux_sym_7331 μ *ᵥ m) ⬝ᵥ X *ᵥ aux_sym_7331 μ *ᵥ m := fun X => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose]
  simp only [aux_lem_4235, eq_of_matrix_lem_948, ← Matrix.sub_mul, ← Matrix.mul_sub, d]
  simpa only [← mulVec_mulVec] using l N K a b _ (mem_of_matrix_complex_lem_5 μ hm)

def aux_decl_224 {ι ρ R : Type} (y : ι × ρ → R) (j : ρ) (i : ι) : R := y (i, j)
def aux_sym {ι R : Type} [Zero R] (j : ρ) (x : ι → R) (p : ι × ρ) : R := if p.2 = j then x p.1 else 0
def aux_sym_2926 {ι R : Type} [Zero R] (ρ : Type) [DecidableEq ρ] (X : Matrix ι ι R) : Matrix (ι × ρ) (ι × ρ) R :=
  blockDiagonal fun _ => X
def aux_sym_9569 {ι : Type} (ρ : Type) [Fintype ρ] (Θ : (ι → ℂ) → ℂ) (y : ι × ρ → ℂ) : ℂ := ∏ j, Θ (aux_decl_224 y j)
omit [DecidableEq ι] in
theorem eq_of_matrix_lem_871 {R : Type} [CommRing R] (X : Matrix ι ι R) (y : ι × ρ → R) (j : ρ) : aux_decl_224 (aux_sym_2926 ρ X *ᵥ y) j = X *ᵥ aux_decl_224 y j := by
  ext i; simp [aux_decl_224, aux_sym_2926, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem aux_lem_20922 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (X : Matrix ι ι R) :
    (aux_sym_2926 ρ X).map f = aux_sym_2926 ρ (X.map f) := blockDiagonal_map _ _ (map_zero f)
theorem eq_of_matrix_lem_415 (X : Matrix ι ι ℤ) : aux_sym_9701 (aux_sym_2926 ρ X) = aux_sym_2926 ρ (aux_sym_9701 X) := aux_lem_20922 (Int.castRingHom ℂ) X
theorem eq_of_matrix_lem_567 (X : Matrix ι ι ℤ) : aux_sym_1372 (aux_sym_2926 ρ X) = aux_sym_2926 ρ (aux_sym_1372 X) := aux_lem_20922 (Int.castRingHom ℝ) X
theorem eq_of_matrix_lem_543 (X : Matrix ι ι ℝ) : aux_sym_267 (aux_sym_2926 ρ X) = aux_sym_2926 ρ (aux_sym_267 X) := aux_lem_20922 ofRealHom X
omit [DecidableEq ι] in
theorem aux_lem_9406 {R : Type} [CommRing R] (X Y : Matrix ι ι R) : aux_sym_2926 ρ X * aux_sym_2926 ρ Y = aux_sym_2926 ρ (X * Y) := (blockDiagonal_mul _ _).symm
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem aux_lem_1771 {R : Type} [CommRing R] (X : Matrix ι ι R) : (aux_sym_2926 ρ X)ᵀ = aux_sym_2926 ρ Xᵀ := blockDiagonal_transpose _
omit [Fintype ι] [Fintype ρ] in
theorem matrix_eq_lem_98 {R : Type} [CommRing R] : aux_sym_2926 ρ (-1 : Matrix ι ι R) = -1 :=
  (blockDiagonal_neg _).trans (congrArg _ blockDiagonal_one)
theorem sum_eq_lem_702 (x y : ι × ρ → ℂ) : aux_sym_165 (aux_sym_2926 ρ Ω) x y = ∑ j, aux_sym_165 Ω (aux_decl_224 x j) (aux_decl_224 y j) := by
  simp only [aux_sym_165, eq_of_matrix_lem_415, ← eq_of_matrix_lem_871]
  simp [dotProduct, Fintype.sum_prod_type_right, aux_decl_224]
theorem aux_lem_12981 {α : Type} (t : Finset α) (f : α → ℂ) : ex (∑ j ∈ t, f j) = ∏ j ∈ t, ex (f j) := by
  simp [ex, Finset.mul_sum, exp_sum]
theorem prod_eq_of_complex_lem_27 (f : (ι → ℂ) → ℂ) (x y : ι × ρ → ℂ) : L (aux_sym_2926 ρ Ω) x (aux_sym_9569 ρ f) y = ∏ j, L Ω (aux_decl_224 x j) f (aux_decl_224 y j) := by
  simp only [eq_of_matrix_complex_lem, Finset.prod_mul_distrib, ← aux_lem_12981, sum_eq_lem_702, ← Finset.sum_div, Finset.sum_neg_distrib]; rfl
omit [Fintype ρ] in
theorem aux_eq_lem_15255 {ι R : Type} [Zero R] (j j' : ρ) (x : ι → R) : aux_decl_224 (aux_sym j x) j' = if j' = j then x else 0 := by
  ext i; simp only [aux_decl_224, aux_sym]; split_ifs <;> rfl
theorem aux_eq_lem_1859 (j : ρ) (x : ι → ℂ) (y : ι × ρ → ℂ) : aux_sym_165 (aux_sym_2926 ρ Ω) (aux_sym j x) y = aux_sym_165 Ω x (aux_decl_224 y j) := by
  rw [sum_eq_lem_702, Finset.sum_eq_single j (fun b _ h => by rw [aux_eq_lem_15255, if_neg h, aux_eq_zero_lem_1988]) (by simp), aux_eq_lem_15255, if_pos rfl]
theorem iff_of_complex_lem_113 {ι ρ : Type} {c : ℂ} {y : ι × ρ → ℂ} : c • y ∈ aux_sym_1357 (ι × ρ) ↔ ∀ j, c • aux_decl_224 y j ∈ aux_sym_1357 ι := by
  refine ⟨fun ⟨m, h⟩ j => ⟨aux_decl_224 m j, funext fun i => congrFun h (i, j)⟩, fun h => ?_⟩
  choose m hm using h
  exact ⟨fun p => m p.2 p.1, funext fun p => congrFun (hm p.2) p.1⟩
theorem aux_sym_2482.pow (D : aux_sym_2482 Ω χ J Θ) : aux_sym_2482 (aux_sym_2926 ρ Ω) (fun m => ∏ j, χ (aux_decl_224 m j)) (aux_sym_2926 ρ J) (aux_sym_9569 ρ Θ) := by
  obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y₀ ≠ 0 := hy
  refine ⟨⟨?_, ?_⟩, ?_, ?_, fun m => ?_, ⟨?_, fun v aux_sym_6589 y => ?_⟩, fun m => funext fun y => ?_,
    Function.ne_iff.2 ⟨fun p => y₀ p.1, Finset.prod_ne_zero_iff.2 fun _ _ => hy⟩, fun f hf hl => ?_⟩
  · rw [aux_lem_1771, D.form.aux_sym_3752]; exact blockDiagonal_neg _
  · rw [aux_lem_9406, D.form.sq, matrix_eq_lem_98]
  · rw [aux_lem_9406, D.sq, matrix_eq_lem_98]
  · rw [eq_of_matrix_lem_567, aux_lem_1771, aux_lem_9406, aux_lem_9406, eq_neg_of_add_eq_zero_left D.sp]
    exact add_eq_zero_iff_eq_neg.2 (blockDiagonal_neg _)
  · simp only [← Finset.prod_mul_distrib, D.aux_sym_6061, Finset.prod_const_one]
  · have : ∀ t : Finset ρ, aux_sym_10343 fun y : ι × ρ → ℂ => ∏ j ∈ t, Θ (aux_decl_224 y j) := fun t => by
      induction t using Finset.induction_on with
      | empty => simpa using complex_lem_36 1
      | insert j t h ih =>
        have := (D.aux_sym_5811.1.comp (LinearMap.funLeft ℂ ℂ fun i => (i, j)) 0).mul ih
        simp only [add_zero, Finset.prod_insert h] at this ⊢; exact this
    exact this _
  · rw [sum_eq_lem_702, ← Finset.sum_neg_distrib, Finset.sum_div, aux_lem_12981, aux_sym_9569, aux_sym_9569, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => D.aux_sym_5811.2 (aux_decl_224 v j) (by rw [← eq_of_matrix_lem_871, ← eq_of_matrix_lem_543, aux_sym_6589]; rfl) _
  · rw [prod_eq_of_complex_lem_27, Pi.smul_apply, aux_sym_9569, smul_eq_mul, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => congrFun (D.law (aux_decl_224 m j)) _
  · have aux_sym_10896 : ∀ (j : ρ) (x z : ι → ℂ), aux_sym j (x + z) = aux_sym j x + aux_sym j z := fun j x z => by
      ext p; simp only [aux_sym, Pi.add_apply]; split_ifs <;> simp
    have h1 : ∀ (j : ρ) (w : ι × ρ → ℂ), aux_decl_224 w j = 0 → ∃ c : ℂ, (fun z => f (aux_sym j z + w)) = c • Θ := fun j w hw => by
      have e : ∀ z, aux_decl_224 (aux_sym j z + w) j = z := fun z => by
        ext i; simpa [aux_decl_224, aux_sym] using congrFun hw i
      refine D.uniq _ ⟨hf.1.comp ⟨⟨aux_sym j, aux_sym_10896 j⟩, fun c x => by ext p; simp [aux_sym]⟩ w, fun v aux_sym_6589 z => ?_⟩
        fun m => iff_of_complex_lem_82.2 fun z => ?_
      · have := hf.2 (aux_sym j v) (by
          ext ⟨i, j'⟩
          refine congrFun (?_ : aux_decl_224 (aux_sym_267 (aux_sym_2926 ρ J) *ᵥ aux_sym j v) j' = I • aux_decl_224 (aux_sym j v) j') i
          rw [eq_of_matrix_lem_543, eq_of_matrix_lem_871, aux_eq_lem_15255]; split_ifs <;> simp [aux_sym_6589]) (aux_sym j z + w)
        rwa [aux_eq_lem_1859, e, add_right_comm, ← aux_sym_10896] at this
      · have := iff_of_complex_lem_82.1 (hl (aux_sym j m)) (aux_sym j z + w)
        rwa [show aux_sym_7755 (aux_sym j m) = aux_sym j (aux_sym_7755 m) by ext p; simp [aux_sym, aux_eq_lem_4516], aux_eq_lem_1859, e, add_right_comm, ← aux_sym_10896,
          Finset.prod_eq_single j (fun b _ h => by rw [aux_eq_lem_15255, if_neg h, D.aux_lem_30418]) (by simp), aux_eq_lem_15255, if_pos rfl] at this
    have h2 : ∀ (y : ι × ρ → ℂ) (t : Finset ρ), f y * Θ y₀ ^ t.card =
        (f fun p => if p.2 ∈ t then y₀ p.1 else y p) * ∏ j ∈ t, Θ (aux_decl_224 y j) := fun y t => by
      induction t using Finset.induction_on with
      | empty => simp
      | insert j t h ih =>
        obtain ⟨c, hc⟩ := h1 j (fun p => if p.2 = j then 0 else if p.2 ∈ t then y₀ p.1 else y p) (by ext; simp [aux_decl_224])
        have a1 : (f fun p => if p.2 ∈ t then y₀ p.1 else y p) = c * Θ (aux_decl_224 y j) :=
          Eq.trans (congrArg f (by ext ⟨i, j'⟩; by_cases e : j' = j <;> simp [aux_sym, aux_decl_224, e, h])) (congrFun hc _)
        have a2 : (f fun p => if p.2 ∈ insert j t then y₀ p.1 else y p) = c * Θ y₀ :=
          Eq.trans (congrArg f (by ext ⟨i, j'⟩; by_cases e : j' = j <;> simp [aux_sym, e])) (congrFun hc _)
        rw [Finset.card_insert_of_notMem h, Finset.prod_insert h, pow_succ, ← mul_assoc, ih, a1, a2]; ring
    refine ⟨(f fun p => y₀ p.1) / Θ y₀ ^ Fintype.card ρ, funext fun y => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hy)]
    simpa [aux_sym_9569] using h2 y Finset.univ
theorem of_matrix_lem_108 {N : ℕ} {X Y : Matrix ι ι ℤ} (h : aux_sym_2711 N X Y) : aux_sym_2711 N (aux_sym_2926 ρ X) (aux_sym_2926 ρ Y) :=
  aux_iff_lem_1224.2 (by rw [aux_eq_lem_4576, aux_eq_lem_4576, aux_lem_20922, aux_lem_20922, aux_iff_lem_1830.1 h])
theorem Val.pow (h : Val σ Θ aux_sym_2771 u κ) : Val σ (aux_sym_9569 ρ Θ) (aux_sym_9569 ρ aux_sym_2771) (fun N => aux_sym_2926 ρ (u N)) (κ ^ Fintype.card ρ) :=
  ⟨pow_ne_zero _ h.1, fun N K a b y hy => by
    simp only [aux_sym_9569, map_prod, h.2 N K a b _ (iff_of_complex_lem_113.1 hy _), Finset.prod_mul_distrib, eq_of_matrix_lem_415, eq_of_matrix_lem_871, Finset.prod_const,
      Finset.card_univ]⟩
theorem AuxNs4148.pow (h : AuxNs4148 Ω σ Θ aux_sym_2771 u) : AuxNs4148 (aux_sym_2926 ρ Ω) σ (aux_sym_9569 ρ Θ) (aux_sym_9569 ρ aux_sym_2771) fun N => aux_sym_2926 ρ (u N) := by
  obtain ⟨κ, V⟩ := h.val
  refine ⟨fun N N' a b => of_matrix_lem_108 (h.aux_sym_6375 N N' a b), fun N hN => (h.mul N hN).imp fun k a => ⟨a.1, ?_⟩, _, Val.pow V⟩
  rw [aux_lem_1771, aux_lem_9406, aux_lem_9406, show k • aux_sym_2926 ρ Ω = aux_sym_2926 ρ (k • Ω) from (blockDiagonal_smul k _).symm]; exact of_matrix_lem_108 a.2
theorem aux_lem_31220 {N : ℕ} {y y' : ι × ρ → ℂ} {c : ρ → ℂ} (h : ∀ j, aux_sym_5904 Ω σ Θ aux_sym_2771 u N (aux_decl_224 y j) (aux_decl_224 y' j) (c j)) :
    aux_sym_5904 (aux_sym_2926 ρ Ω) σ (aux_sym_9569 ρ Θ) (aux_sym_9569 ρ aux_sym_2771) (fun N => aux_sym_2926 ρ (u N)) N y y' (∏ j, c j) := fun x hx => by
  simp only [prod_eq_of_complex_lem_27, map_prod, h _ _ (iff_of_complex_lem_113.1 hx _), Finset.prod_mul_distrib, eq_of_matrix_lem_415, eq_of_matrix_lem_871]
theorem AuxNs3281.aux_lem_31521 (S : AuxNs3281 Ω σ Θ aux_sym_2771 u κ) : aux_sym_9228 (aux_sym_2926 ρ Ω) σ (aux_sym_9569 ρ Θ) (aux_sym_9569 ρ aux_sym_2771) fun N => aux_sym_2926 ρ (u N) := by
  intro N y p q a b hN hy hp hq h1 h2
  obtain ⟨χ', J', D'⟩ := S.D'
  choose x hx x0 using fun j => S.F.aux_sym_82 N (y := aux_decl_224 y j) fun i => hy (i, j)
  have col : ∀ {p a}, aux_sym_5904 (aux_sym_2926 ρ Ω) σ (aux_sym_9569 ρ Θ) (aux_sym_9569 ρ aux_sym_2771) (fun N => aux_sym_2926 ρ (u N)) (2 * N) y p a → ∀ j, ∃ c,
      aux_sym_5904 Ω σ Θ aux_sym_2771 u (2 * N) (aux_decl_224 y j) (aux_decl_224 p j) c := fun {p a} h j => by
    refine ⟨a * (∏ l ∈ Finset.univ.erase j, L Ω (aux_sym_9701 (u (2 * (2 * N) ^ 2)) *ᵥ x l) aux_sym_2771 (aux_decl_224 p l)) /
      ∏ l ∈ Finset.univ.erase j, σ (L Ω (x l) Θ (aux_decl_224 y l)), fun z hz => ?_⟩
    have e : ∀ l, aux_decl_224 (fun r : ι × ρ => Function.update x j z r.2 r.1) l = Function.update x j z l := fun _ => rfl
    have := h (fun r => Function.update x j z r.2 r.1) (iff_of_complex_lem_113.2 fun l => by
      rw [e, Function.update_apply]; split_ifs; exacts [hz, hx l])
    simp only [prod_eq_of_complex_lem_27, map_prod, eq_of_matrix_lem_415, eq_of_matrix_lem_871, e, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self,
      map_mul] at this
    have aux_sym_9551 : ∀ F : ρ → (ι → ℂ) → ℂ, ∏ l ∈ Finset.univ.erase j, F l (Function.update x j z l) =
        ∏ l ∈ Finset.univ.erase j, F l (x l) := fun F =>
      Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [aux_sym_9551 fun l w => σ (L Ω w Θ (aux_decl_224 y l)), aux_sym_9551 fun l w => L Ω (aux_sym_9701 (u (2 * (2 * N) ^ 2)) *ᵥ w) aux_sym_2771 (aux_decl_224 p l)] at this
    rw [div_mul_eq_mul_div, eq_div_iff (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero σ).2 (x0 l)), this]; ring
  choose c1 g1 using col h1
  choose c2 g2 using col h2
  choose w hw e _ using fun j => S.aux_lem_361 hN (fun i => hy (i, j)) (fun i => hp (i, j)) (fun i => hq (i, j)) (g1 j) (g2 j)
  have aux_sym_6589 : (fun r : ι × ρ => w r.2 r.1) ∈ aux_sym_1357 (ι × ρ) := by
    rw [← one_smul ℂ (fun r : ι × ρ => w r.2 r.1)]; exact iff_of_complex_lem_113.2 fun j => by rw [one_smul]; exact hw j
  obtain rfl : q = p + (2 * N : ℂ) • fun r : ι × ρ => w r.2 r.1 := funext fun r => congrFun (e r.2) r.1
  exact ⟨_, aux_sym_6589, rfl, (h2.const (h1.shift D'.pow aux_sym_6589) ⟨fun r => x r.2 r.1, iff_of_complex_lem_113.2 hx, by
    rw [prod_eq_of_complex_lem_27]; exact Finset.prod_ne_zero_iff.2 fun j _ => x0 j⟩).2⟩
def aux_sym_5049 {ι ρ R : Type} (X : Matrix ι ρ R) : Matrix (ι × ρ) Unit R := Matrix.of fun p _ => X p.1 p.2
def aux_sym_10342 {R : Type} [CommRing R] (X : Matrix ρ ρ R) : Matrix Unit Unit R := Matrix.of fun _ _ => X.trace
theorem aux_sym_3872.pow (l : aux_sym_3872 Ω σ Θ aux_sym_2771 u κ v v' s s' B C) : aux_sym_3872 (aux_sym_2926 ρ Ω) σ (aux_sym_9569 ρ Θ) (aux_sym_9569 ρ aux_sym_2771) (fun N => aux_sym_2926 ρ (u N))
    (κ ^ Fintype.card ρ) (aux_sym_5049 v) (aux_sym_5049 v') (aux_sym_10342 s) (aux_sym_10342 s') (fun K => aux_sym_5049 (B K)) fun K => aux_sym_10342 (C K) := fun N K a b m hm => by
  have e1 : ∀ (X : Matrix ι ρ ℂ) j, aux_decl_224 (aux_sym_5049 X *ᵥ m) j = X *ᵥ Pi.single j (m ()) := fun X j => by
    ext i; simp [aux_decl_224, aux_sym_5049, mulVec, dotProduct, Pi.single_apply]
  have e2 : ∀ X : Matrix ρ ρ ℂ, m ⬝ᵥ aux_sym_10342 X *ᵥ m = ∑ j, Pi.single j (m ()) ⬝ᵥ X *ᵥ Pi.single j (m ()) := fun X => by
    simp [aux_sym_10342, mulVec, dotProduct, Pi.single_apply, trace, Finset.mul_sum, Finset.sum_mul]
  have aux_sym_7858 : aux_sym_10342 s' - aux_sym_7331 (aux_sym_10342 (C K)) = aux_sym_10342 (s' - aux_sym_7331 (C K)) := by ext; simp [aux_sym_10342, aux_sym_7331, trace]
  obtain ⟨n, hn⟩ := hm
  convert aux_lem_31220 (y := aux_sym_5049 v *ᵥ m) (y' := aux_sym_5049 (v' - aux_sym_7331 (B K)) *ᵥ m) fun j => (e1 _ j).symm ▸ (e1 _ j).symm ▸
    l N K a b (Pi.single j (m ())) ⟨Pi.single j (n ()), by
      ext i; by_cases h : i = j <;> simp [aux_eq_lem_4516, h]; exact congrFun hn ()⟩ using 1
  · rfl
  beta_reduce
  rw [aux_sym_7858, e2, e2, sum_eq_lem_702, show aux_sym_7331 (aux_sym_5049 (B K)) = aux_sym_5049 (aux_sym_7331 (B K)) from rfl]
  simp only [e1, Finset.prod_div_distrib, Finset.prod_mul_distrib, ← map_prod, ← aux_lem_12981, ← Finset.sum_div,
    Finset.sum_add_distrib, Finset.prod_const, Finset.card_univ]

end aux_sym_9078.AuxNs6879
