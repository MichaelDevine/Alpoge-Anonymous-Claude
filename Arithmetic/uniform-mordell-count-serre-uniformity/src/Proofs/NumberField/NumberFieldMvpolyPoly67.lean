module
public import Proofs.NumberField.NumberFieldDerivationMvpolyNeZero

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 Finset AuxNs3019.AuxNs6255.NumberFieldDerivationNs

section AuxNs6858
variable {G : ℕ → ℕ}

private def auxDef_2614 (g : ℕ) : ℕ := 3 * (g.factorial * (g * (g + 3) + 3) + 1)

private def auxDef_5814 (g : ℕ) : ℕ := g * (g + 5) + 4

private def auxDef_666 (g : ℕ) : ℕ := (g + 1) ^ 2 * (auxDef_2614 g + 6)

private def auxDef_12198 (g D : ℕ) : ℕ :=
  2 * ((2 * D).factorial + 1) + (auxDef_666 g * auxDef_5814 g) ^ (4 ^ (2 * D))

private def auxDef_8858 (g D : ℕ) : ℕ :=
  D.factorial * (2 * (((g + 1) ^ (2 * D) + 1) * (auxDef_12198 g D + 3)) ^ D + 1) + 1

private lemma aux_lem_13978 (g X : ℕ) (hX : auxDef_666 g ≤ X) (h1 : 1 ≤ X) :
    (g + 1) * ((g + 1) * (auxDef_2614 g + 2 * X ^ 3 + 1) + 1 + 1) + 1 ≤ X ^ 4 := by
  have hY : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ h1
  unfold auxDef_666 at hX
  generalize hS : auxDef_2614 g = S at hX ⊢
  have ha : 1 ≤ g + 1 := by omega
  generalize g + 1 = a at ha hX ⊢
  generalize hY' : X ^ 3 = Y at hY
  have h_step_15949 : X ^ 4 = X * Y := by rw [← hY']; ring
  rw [h_step_15949]
  have e1 : S + 2 * Y + 4 ≤ (S + 6) * Y := by nlinarith
  have e2 : a * (a * (S + 2 * Y + 1) + 1 + 1) + 1 ≤ a ^ 2 * (S + 2 * Y + 4) := by nlinarith
  have aux_sym_7858 : a ^ 2 * (S + 2 * Y + 4) ≤ a ^ 2 * ((S + 6) * Y) := Nat.mul_le_mul_left _ e1
  have aux_sym_755 : a ^ 2 * ((S + 6) * Y) ≤ X * Y := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hX
  omega

private lemma aux_le_lem_8332 (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

private lemma aux_mono_lem_62 (hG : aux_sym_8606 G) (b : ℕ) : Monotone fun i => G^[i] b :=
  monotone_nat_of_le_succ fun i => by
    simp only [Function.iterate_succ_apply']
    exact aux_le_lem_8332 hG _

private lemma aux_le_lem_3923 (hG : aux_sym_8606 G) {x i j b : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (aux_mono_lem_62 hG b hij)

private lemma aux_le_lem_9569 (hG : aux_sym_8606 G) {x y B : ℕ} (hx : x ≤ B) (hy : y ≤ B) :
    x ^ y ≤ G B :=
  calc x ^ y ≤ (B + 2) ^ y := Nat.pow_le_pow_left (by omega) _
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G B := hG.2 B

private lemma aux_le_lem_2784 (hG : aux_sym_8606 G) {x y B : ℕ} (hx : x ≤ B) (hy : y ≤ B) :
    x * y ≤ G B :=
  calc x * y ≤ (B + 2) ^ 2 := by nlinarith
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G B := hG.2 B

private lemma aux_le_lem_1415 (hG : aux_sym_8606 G) {x y B : ℕ} (hx : x ≤ B) (hy : y ≤ B) :
    x + y ≤ G B :=
  calc x + y ≤ (B + 2) ^ 2 := by nlinarith
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G B := hG.2 B

private lemma aux_le_lem_10209 (hG : aux_sym_8606 G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact aux_le_lem_1415 hG hx hy

private lemma aux_le_lem_4408 (hG : aux_sym_8606 G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact aux_le_lem_2784 hG hx hy

private lemma aux_le_lem_9746 (hG : aux_sym_8606 G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact aux_le_lem_9569 hG hx hy

private lemma aux_le_lem_6988 (hG : aux_sym_8606 G) {x i b : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.factorial_le_pow x).trans (aux_le_lem_9569 hG hx hx)

private lemma aux_le_lem_9168 (hG : aux_sym_8606 G) {c : ℕ} (hc : c ≤ 4) (i b : ℕ) :
    c ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h : 2 ^ 2 ≤ (G^[i] b + 2) ^ (G^[i] b + 2) :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have := hG.2 (G^[i] b)
  omega

private lemma aux_le_lem_5767 (hG : aux_sym_8606 G) (g D : ℕ) :
    auxDef_8858 g D * (G (g + 2 * D) + (2 * D).factorial + 1) ≤ G^[99] (g + D) := by
  set b := g + D
  have hg : g ≤ G^[0] b := by simp only [Function.iterate_zero, id]; omega
  have hD : D ≤ G^[0] b := by simp only [Function.iterate_zero, id]; omega
  have h1 : 1 ≤ G^[1] b := aux_le_lem_9168 hG (by norm_num) 0 b
  have h2 : 2 ≤ G^[1] b := aux_le_lem_9168 hG (by norm_num) 0 b
  have h3 : 3 ≤ G^[1] b := aux_le_lem_9168 hG (by norm_num) 0 b
  have h4 : 4 ≤ G^[1] b := aux_le_lem_9168 hG (by norm_num) 0 b
  have h5 : 5 ≤ G^[2] b := by simpa using aux_le_lem_10209 hG h4 h1
  have aux_sym_10106 : 6 ≤ G^[2] b := by simpa using aux_le_lem_10209 hG h3 h3
  have hg1 : g + 1 ≤ G^[2] b := aux_le_lem_10209 hG (aux_le_lem_3923 hG hg (by norm_num)) h1
  have hg3 : g + 3 ≤ G^[2] b := aux_le_lem_10209 hG (aux_le_lem_3923 hG hg (by norm_num)) h3
  have h_step_18048 : g * (g + 3) ≤ G^[3] b := aux_le_lem_4408 hG (aux_le_lem_3923 hG hg (by norm_num)) hg3
  have hA : g * (g + 3) + 3 ≤ G^[4] b := aux_le_lem_10209 hG h_step_18048 (aux_le_lem_3923 hG h3 (by norm_num))
  have hf : g.factorial ≤ G^[1] b := aux_le_lem_6988 hG hg
  have hB : g.factorial * (g * (g + 3) + 3) ≤ G^[5] b :=
      aux_le_lem_4408 hG (aux_le_lem_3923 hG hf (by norm_num)) hA
  have hC : g.factorial * (g * (g + 3) + 3) + 1 ≤ G^[6] b :=
    aux_le_lem_10209 hG hB (aux_le_lem_3923 hG h1 (by norm_num))
  have hInv : auxDef_2614 g ≤ G^[7] b := aux_le_lem_4408 hG (aux_le_lem_3923 hG h3 (by norm_num)) hC
  have h_step_22290 : auxDef_2614 g + 6 ≤ G^[8] b := aux_le_lem_10209 hG hInv (aux_le_lem_3923 hG aux_sym_10106 (by norm_num))
  have hsq : (g + 1) ^ 2 ≤ G^[3] b := aux_le_lem_9746 hG hg1 (aux_le_lem_3923 hG h2 (by norm_num))
  have h_step_2522 : auxDef_666 g ≤ G^[9] b := aux_le_lem_4408 hG (aux_le_lem_3923 hG hsq (by norm_num)) h_step_22290
  have h_step_11169 : g + 5 ≤ G^[3] b := aux_le_lem_10209 hG (aux_le_lem_3923 hG hg (by norm_num)) h5
  have h_step_36749 : g * (g + 5) ≤ G^[4] b := aux_le_lem_4408 hG (aux_le_lem_3923 hG hg (by norm_num)) h_step_11169
  have h_step_23429 : auxDef_5814 g ≤ G^[5] b := aux_le_lem_10209 hG h_step_36749 (aux_le_lem_3923 hG h4 (by norm_num))
  have h_step_33728 : auxDef_666 g * auxDef_5814 g ≤ G^[10] b :=
      aux_le_lem_4408 hG h_step_2522 (aux_le_lem_3923 hG h_step_23429 (by norm_num))
  have h2D : 2 * D ≤ G^[1] b := by rw [two_mul]; exact aux_le_lem_10209 hG hD hD
  have h_step_44059 : 4 ^ (2 * D) ≤ G^[2] b := aux_le_lem_9746 hG h4 h2D
  have hX : (auxDef_666 g * auxDef_5814 g) ^ (4 ^ (2 * D)) ≤ G^[11] b :=
    aux_le_lem_9746 hG h_step_33728 (aux_le_lem_3923 hG h_step_44059 (by norm_num))
  have h_step_9062 : (2 * D).factorial ≤ G^[2] b := aux_le_lem_6988 hG h2D
  have h_step_50223 : (2 * D).factorial + 1 ≤ G^[3] b := aux_le_lem_10209 hG h_step_9062 (aux_le_lem_3923 hG h1 (by norm_num))
  have h2f : 2 * ((2 * D).factorial + 1) ≤ G^[4] b :=
      aux_le_lem_4408 hG (aux_le_lem_3923 hG h2 (by norm_num)) h_step_50223
  have hE : auxDef_12198 g D ≤ G^[12] b := aux_le_lem_10209 hG (aux_le_lem_3923 hG h2f (by norm_num)) hX
  have hS : (g + 1) ^ (2 * D) ≤ G^[3] b := aux_le_lem_9746 hG hg1 (aux_le_lem_3923 hG h2D (by norm_num))
  have hS1 : (g + 1) ^ (2 * D) + 1 ≤ G^[4] b := aux_le_lem_10209 hG hS (aux_le_lem_3923 hG h1 (by norm_num))
  have aux_sym_3652 : auxDef_12198 g D + 3 ≤ G^[13] b := aux_le_lem_10209 hG hE (aux_le_lem_3923 hG h3 (by norm_num))
  have hM : ((g + 1) ^ (2 * D) + 1) * (auxDef_12198 g D + 3) ≤ G^[14] b :=
    aux_le_lem_4408 hG (aux_le_lem_3923 hG hS1 (by norm_num)) aux_sym_3652
  have h_step_38491 : (((g + 1) ^ (2 * D) + 1) * (auxDef_12198 g D + 3)) ^ D ≤ G^[15] b :=
    aux_le_lem_9746 hG hM (aux_le_lem_3923 hG hD (by norm_num))
  have h_step_50112 : 2 * (((g + 1) ^ (2 * D) + 1) * (auxDef_12198 g D + 3)) ^ D ≤ G^[16] b :=
    aux_le_lem_4408 hG (aux_le_lem_3923 hG h2 (by norm_num)) h_step_38491
  have h_step_38809 : 2 * (((g + 1) ^ (2 * D) + 1) * (auxDef_12198 g D + 3)) ^ D + 1 ≤ G^[17] b :=
    aux_le_lem_10209 hG h_step_50112 (aux_le_lem_3923 hG h1 (by norm_num))
  have hDf : D.factorial ≤ G^[1] b := aux_le_lem_6988 hG hD
  have hH : D.factorial * (2 * (((g + 1) ^ (2 * D) + 1) * (auxDef_12198 g D + 3)) ^ D + 1) ≤
      G^[18] b := aux_le_lem_4408 hG (aux_le_lem_3923 hG hDf (by norm_num)) h_step_38809
  have h_step_52281 : auxDef_8858 g D ≤ G^[19] b := aux_le_lem_10209 hG hH (aux_le_lem_3923 hG h1 (by norm_num))
  have h_step_234 : g + 2 * D ≤ G^[2] b := aux_le_lem_10209 hG (aux_le_lem_3923 hG hg (by norm_num)) h2D
  have h_step_2695 : G (g + 2 * D) ≤ G^[3] b := by
    rw [Function.iterate_succ_apply']; exact hG.1 h_step_234
  have aux_sym_9572 : G (g + 2 * D) + (2 * D).factorial ≤ G^[4] b :=
    aux_le_lem_10209 hG h_step_2695 (aux_le_lem_3923 hG h_step_9062 (by norm_num))
  have hT : G (g + 2 * D) + (2 * D).factorial + 1 ≤ G^[5] b :=
    aux_le_lem_10209 hG aux_sym_9572 (aux_le_lem_3923 hG h1 (by norm_num))
  exact aux_le_lem_3923 hG (aux_le_lem_4408 hG h_step_52281 (aux_le_lem_3923 hG hT (by norm_num))) (by norm_num)

end AuxNs6858

section Main
variable {F L : Type} [Field F] [Field L]

private lemma det_eq_of_matrix_lem_29 (z : AuxStruct13 L F) {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι L)
    (h : ∀ i j, A i j ∈ z.A) : z.val A.det = (A.map z.val).det := by
  let A' : Matrix ι ι z.A := fun i j => ⟨A i j, h i j⟩
  have hA : A = A'.map z.A.subtype := by ext i j; rfl
  have aux_sym_6395 : A.det = z.A.subtype A'.det := by rw [hA, RingHom.map_det]; rfl
  rw [aux_sym_6395]
  change z.val ((A'.det : z.A) : L) = _
  rw [aux_sym_6400 (A'.det).2, Subtype.coe_eta, RingHom.map_det]
  congr 1
  ext i j
  change z.φ (A' i j) = z.val (A i j)
  rw [aux_sym_6400 (h i j)]



end Main

public theorem aux_lem_10163 : auxDef_10077 := by
  intro _ G G' hL _ hT F K _ _ _ _ 𝓑 P₀ y g H q P z hS hq hN hE e he D β
  classical
  have hG : aux_sym_8606 G := hL.1
  have hcard : Fintype.card 𝓑.AuxNs73 ≤ g := hS.card_le
  have hH : 0 ≤ H := (aux_le_lem_3525 _).trans (hS.table 0 0 0 0)
  have h_step_20082 : ∀ j l r, 𝓑.D^[r] (𝓑.dual l) ∈ (q j).1 := by
    intro j l r
    induction r with
    | zero => exact ((hq j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).1
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact (hq j).1 _ ih
  have h_step_38711 : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((hq j).2.2 _ (Or.inl rfl)).1
  have h_step_16278 : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b => by
    unfold AuxNs143.s
    exact mul_mem (pow_mem (h_step_38711 j) _) (h_step_20082 j b.1 0)
  have hmem : ∀ j f, f ∈ (q j).1 →
      P.x (.inl j) f ∈ z.A ∧ z.val (P.x (.inl j) f) = aux_sym_42 (q j) f :=
    fun j f hf => hE.mem (.inl j) f hf
  let gen : ℕ → Set P.L := fun k => {a | ∃ j, a = P.x (.inl j) 𝓑.t} ∪
    {a | ∃ j l r, r ≤ k ∧ a = P.x (.inl j) (𝓑.D^[r] (𝓑.dual l))}
  let c : ℝ := G (g + 2 * D) * (1 + H) + (2 * D).factorial + 1
  have aux_sym_4939 : ∀ b, 1 ≤ G b := fun b => le_trans (Nat.one_le_pow _ _ (by omega)) (hG.2 b)
  have hc : 1 ≤ c := by
    have : 0 ≤ (G (g + 2 * D) : ℝ) * (1 + H) := by positivity
    simp only [c]; linarith [(Nat.cast_nonneg (2 * D).factorial : (0 : ℝ) ≤ _)]
  have h_step_51812 : ∀ k ≤ 2 * D, ∀ a ∈ gen k, a ∈ z.A ∧ ht (z.val a) ≤ c := by
    intro k hk a ha
    rcases ha with ⟨j, rfl⟩ | ⟨j, l, r, hr, rfl⟩
    · obtain ⟨h1, h2⟩ := hmem j _ (h_step_38711 j)
      refine ⟨h1, ?_⟩
      rw [h2]
      have aux_sym_6589 := ((hq j).2.2 _ (Or.inl rfl)).2
      have : H ≤ G (g + 2 * D) * (1 + H) := by
        have : (1 : ℝ) ≤ G (g + 2 * D) := by exact_mod_cast aux_sym_4939 _
        nlinarith
      simp only [c]; linarith [(Nat.cast_nonneg (2 * D).factorial : (0 : ℝ) ≤ _)]
    · obtain ⟨h1, h2⟩ := hmem j _ (h_step_20082 j l r)
      refine ⟨h1, ?_⟩
      rw [h2]
      set v := aux_sym_42 (q j) (𝓑.D^[r] (𝓑.dual l))
      have hT' := hT F K 𝓑 P₀ y g H (q j) hS (hq j) l r
      have hfac : (r.factorial : F) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
      have aux_sym_6589 : v = v / r.factorial * r.factorial := by field_simp
      have h3 : ht v ≤ G (g + r) * (1 + H) + r.factorial := by
        rw [aux_sym_6589]
        exact (aux_le_lem_773 _ _).trans (add_le_add hT' (aux_sym_2843 _))
      have h_step_40784 : (G (g + r) : ℝ) ≤ G (g + 2 * D) := by
        exact_mod_cast hG.1 (by omega)
      have hfm : (r.factorial : ℝ) ≤ (2 * D).factorial := by
        exact_mod_cast Nat.factorial_le (by omega)
      have : (G (g + r) : ℝ) * (1 + H) ≤ G (g + 2 * D) * (1 + H) :=
        mul_le_mul_of_nonneg_right h_step_40784 (by linarith)
      simp only [c]; linarith
  have hd : ∀ j' k, ∀ a ∈ gen k, AuxNs6888 z gen (k + 1) 2 (P.pd (.inl j') a) := by
    intro j' k a ha
    rcases ha with ⟨j, rfl⟩ | ⟨j, l, r, hr, rfl⟩
    · rw [P.fld_2950]
      split_ifs
      · rw [𝓑.fld_969, map_one]; exact aux_lem_3753 le_rfl
      · exact aux_lem_8586 (by omega)
    · rw [P.fld_2950]
      split_ifs with hj
      · have : P.x (.inl j') (𝓑.D (𝓑.D^[r] (𝓑.dual l))) ∈ gen (k + 1) := by
          refine Or.inr ⟨j', l, r + 1, by omega, ?_⟩
          rw [Function.iterate_succ_apply']
        exact (AuxNs6888.gen this).mono le_rfl (by omega)
      · exact aux_lem_8586 (by omega)
  let M : Matrix 𝓑.AuxNs73 𝓑.AuxNs73 P.L := Matrix.of fun j b => aux_sym_317 P (.inl j) b
  have h_step_14710 : ∀ j b, M j b = P.x (.inl j) 𝓑.t ^ (b.2 : ℕ) * P.x (.inl j) (𝓑.dual b.1) := by
    intro j b
    simp [M, aux_sym_317, AuxNs143.s, map_mul, map_pow]
  have h_step_12093 : ∀ j, AuxNs6888 z gen 0 1 (P.x (.inl j) 𝓑.t) :=
    fun j => AuxNs6888.gen (Or.inl ⟨j, rfl⟩)
  have h_step_36636 : ∀ j l, AuxNs6888 z gen 0 1 (P.x (.inl j) (𝓑.dual l)) :=
    fun j l => AuxNs6888.gen (Or.inr ⟨j, l, 0, le_rfl, rfl⟩)
  have hb2 : ∀ b : 𝓑.AuxNs73, (b.2 : ℕ) ≤ g := fun b => by
    have := b.2.2
    have := hS.aux_sym_1636 b.1
    omega
  have aux_sym_9596 : ∀ j b, AuxNs6888 z gen 0 (g + 3) (M j b) := by
    intro j b
    rw [h_step_14710]
    exact (AuxNs6888.mul (aux_lem_28050 (h_step_12093 j) (hb2 b)) (h_step_36636 j b.1)).mono le_rfl (by omega)
  have h_step_14064 : AuxNs6888 z gen 0 (g.factorial * (g * (g + 3) + 3) + 1) M.det := det_of_matrix_card_lem_4 M aux_sym_9596 hcard
  have h_step_5088 : ∀ j b, M j b ∈ z.A := fun j b => (hmem j _ (h_step_16278 j b)).1
  have h_step_31150 : z.val M.det ≠ 0 := by
    rw [det_eq_of_matrix_lem_29 z M h_step_5088]
    have : M.map z.val = Matrix.of fun j b => aux_sym_42 (q j) (𝓑.s b) := by
      ext j b
      exact (hmem j _ (h_step_16278 j b)).2
    rw [this]
    exact hN.2.2
  have h_step_41091 : ∀ a j, AuxNs6888 z gen 0 (g.factorial * (g * (g + 3) + 3) + 1) (M.adjugate a j) := by
    intro a j
    rw [Matrix.adjugate_apply]
    refine det_of_matrix_card_lem_4 _ (fun i b => ?_) hcard
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact aux_lem_3753 (by omega)
      · exact aux_lem_8586 (by omega)
    · exact aux_sym_9596 i b
  have h_step_52112 : ∀ a j, AuxNs6888 z gen 0 (auxDef_2614 g) (M⁻¹ a j) := by
    intro a j
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact (AuxNs6888.mul (AuxNs6888.inv h_step_14064 h_step_31150) (h_step_41091 a j)).mono le_rfl
      (le_of_eq (by unfold auxDef_2614; ring))
  have h_step_1022 : 1 ≤ auxDef_2614 g := by unfold auxDef_2614; omega
  have h_step_16448 : ∀ a k n x, AuxNs6888 z gen k n x →
      AuxNs6888 z gen (k + 1) ((g + 1) * (auxDef_2614 g + 2 * n ^ 3 + 1) + 1) (aux_decl_104 P a x) := by
    intro a k n x hx
    have happ : aux_decl_104 P a x = ∑ j, M⁻¹ a j * P.pd (.inl j) x := by
      simp [aux_decl_104, M]
    rw [happ]
    refine sum_mem_of_finset_lem_11 _ _ (fun j _ => ?_) (by rw [Finset.card_univ]; omega)
    exact AuxNs6888.mul ((h_step_52112 a j).mono (by omega) le_rfl) (AuxNs6888.aux_decl_81 (P.pd (.inl j)) (hd j) hx)
  have aux_sym_5024 : ∀ k n s (p : MvPolynomial 𝓑.AuxNs73 P.L), AuxNs4968 z gen k n s p →
      AuxNs4968 z gen (k + 1) ((g + 1) * ((g + 1) * (auxDef_2614 g + 2 * n ^ 3 + 1) + 1 + 1) + 1)
        ((g + 1) * s) (mvpolyCoeffSumDef_7 P p) := by
    intro k n s p hp
    unfold mvpolyCoeffSumDef_7
    refine sum_mem_of_mvpoly_finset_lem_16 _ _ (fun a _ => ?_) (by rw [Finset.card_univ]; omega)
    exact (hp.mvpoly_coeff_aux (aux_decl_104 P a) (map_zero _) (fun x hx => h_step_16448 a k n x hx)).aux_lem_387 a
  let f := aux_decl_270 P e / aux_decl_270 P 0
  have hxv : ∀ j, z.val (P.x (.inl j) 𝓑.t) ≠ 0 := fun j => by
    rw [(hmem j _ (h_step_38711 j)).2]
    have := hN.2.1 j 0 (Nat.zero_le _)
    simpa using this
  have hfB : AuxNs6888 z gen 0 (auxDef_5814 g) f := by
    have h1 : aux_decl_270 P e = ∏ j, ((e : P.L) + -P.x (.inl j) 𝓑.t) := by
      simp [aux_decl_270, sub_eq_add_neg]
    have h2 : (aux_decl_270 P 0)⁻¹ = ∏ j, -(P.x (.inl j) 𝓑.t)⁻¹ := by
      rw [aux_decl_270]
      simp only [Nat.cast_zero, zero_sub, ← Finset.prod_inv_distrib, inv_neg]
    have hA := prod_mem_of_finset_lem_2 (N := g) Finset.univ _ (fun j _ =>
      (AuxNs6888.add (AuxNs6888.nat 0 e) (AuxNs6888.neg (h_step_12093 j))).mono le_rfl
        (show e + 1 + 1 + 1 ≤ g + 3 by omega)) (by rw [Finset.card_univ]; exact hcard)
    have hB := prod_mem_of_finset_lem_2 (N := g) Finset.univ _ (fun j _ =>
      AuxNs6888.neg (AuxNs6888.inv (h_step_12093 j) (hxv j))) (by rw [Finset.card_univ]; exact hcard)
    have := AuxNs6888.mul hA hB
    change AuxNs6888 z gen 0 (auxDef_5814 g) (aux_decl_270 P e / aux_decl_270 P 0)
    rw [div_eq_mul_inv, h1, h2]
    exact this.mono le_rfl (le_of_eq (by unfold auxDef_5814; ring))
  have hΛ : 0 < auxDef_666 g * auxDef_5814 g := by unfold auxDef_666 auxDef_5814; positivity
  have h_step_25591 : auxDef_666 g ≤ auxDef_666 g * auxDef_5814 g :=
    Nat.le_mul_of_pos_right _ (by unfold auxDef_5814; omega)
  have hTm : ∀ m, AuxNs4968 z gen m ((auxDef_666 g * auxDef_5814 g) ^ (4 ^ m)) ((g + 1) ^ m)
      ((mvpolyCoeffSumDef_7 P)^[m] (MvPolynomial.C f)) := by
    intro m
    induction m with
    | zero =>
      change AuxNs4968 z gen 0 ((auxDef_666 g * auxDef_5814 g) ^ (4 ^ 0)) ((g + 1) ^ 0)
        (MvPolynomial.C f)
      rw [pow_zero, pow_one, pow_zero]
      exact (mvpoly_lem_171 hfB).mono le_rfl
        (Nat.le_mul_of_pos_left _ (by unfold auxDef_666; positivity)) le_rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hX : auxDef_666 g ≤ (auxDef_666 g * auxDef_5814 g) ^ (4 ^ m) :=
        h_step_25591.trans (Nat.le_self_pow (by positivity) _)
      have hX1 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero (4 ^ m) hΛ.ne')
      refine (aux_sym_5024 _ _ _ _ ih).mono le_rfl ((aux_lem_13978 g _ hX hX1).trans
        (le_of_eq (by rw [← pow_mul, ← pow_succ]))) (le_of_eq (by ring))
  have h_step_7397 : ∀ m : ℕ, z.val ((m.factorial : ℕ) : P.L) ≠ 0 := by
    intro m
    have h := hE.const (m.factorial : F)
    rw [map_natCast] at h
    rw [h.2]
    exact_mod_cast m.factorial_ne_zero
  have h_step_1308 : ∀ m ≤ 2 * D, AuxNs4968 z gen (2 * D) (auxDef_12198 g D) ((g + 1) ^ (2 * D))
      (auxDef_8631 P f m) := by
    intro m hm
    unfold auxDef_8631
    have := AuxNs4968.smul (AuxNs6888.inv (AuxNs6888.nat m m.factorial) (h_step_7397 m)) (hTm m)
    refine this.mono hm ?_ (Nat.pow_le_pow_right (by omega) hm)
    unfold auxDef_12198
    have h1 : m.factorial ≤ (2 * D).factorial := Nat.factorial_le hm
    have h2 : (auxDef_666 g * auxDef_5814 g) ^ (4 ^ m) ≤
        (auxDef_666 g * auxDef_5814 g) ^ (4 ^ (2 * D)) :=
      Nat.pow_le_pow_right hΛ (Nat.pow_le_pow_right (by omega) hm)
    omega
  have h_step_14151 : AuxNs4968 z gen (2 * D) (auxDef_8858 g D)
      (D.factorial * ((g + 1) ^ (2 * D) + 1) ^ D) (mvpolyDef_171 P e D) := by
    unfold mvpolyDef_171 matrixDetDef_10
    refine det_of_mvpoly_matrix_lem_8 _ (fun i j => h_step_1308 _ ?_) (by unfold auxDef_12198; omega) (by simp)
    have := i.isLt
    have := j.isLt
    omega
  rw [coeff_eq_of_mvpoly_lem_40]
  have hc0 := (h_step_14151.2 β).aux_decl_136 h_step_51812 hE.inv hc le_rfl
  refine hc0.2.trans ?_
  have hcast : ((auxDef_8858 g D : ℕ) : ℝ) * (G (g + 2 * D) + (2 * D).factorial + 1) ≤
      G' (g + D) := by
    exact_mod_cast (aux_le_lem_5767 hG g D).trans (hL.2 _)
  have aux_sym_706 : (0 : ℝ) ≤ (2 * D).factorial := Nat.cast_nonneg _
  calc (auxDef_8858 g D : ℝ) * c
      ≤ (auxDef_8858 g D : ℝ) * ((G (g + 2 * D) + (2 * D).factorial + 1) * (1 + H)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        simp only [c]
        nlinarith
    _ ≤ G' (g + D) * (1 + H) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcast (by linarith)

end AuxNs3019.AuxNs6255
