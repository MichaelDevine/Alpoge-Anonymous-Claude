import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation6
import Proofs.NumberField.NumberFieldFinrankNormEq
import Proofs.Derivation.DerivationMvpolyMatrixLe3

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial NumberField Module Height aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs416
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270)

namespace AuxNs6570

private theorem aux_lem_4993 {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F) {x : K}
    (hx : x ∈ z.A) (hi : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have h := aux_lem_585 z hx hi
  rw [mul_inv_cancel₀ h0, aux_lem_319] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem aux_sym_93 {K ι : Type} [Field K] [CharZero K] [Fintype ι] (d : Derivation ℚ K K)
    (g : ι → K) (P : MvPolynomial ι ℤ) : d (aeval g P) = ∑ i, aeval g (pderiv i P) * d (g i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C n =>
    have h : aeval g (C n : MvPolynomial ι ℤ) = algebraMap ℚ K (n : ℚ) := by simp
    rw [h, d.map_algebraMap]
    simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    have h1 : ∀ j, aeval g (pderiv j (p * X i)) =
        aeval g (pderiv j p) * g i + if i = j then aeval g p else 0 := by
      intro j
      rw [pderiv_mul, pderiv_X, Pi.single_apply]
      split_ifs <;> simp
    simp only [h1, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
      add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

private theorem aux_le_lem_9919 (a : ℕ) : 1 ≤ aux_sym_4185 a 2 ∧ aux_sym_4185 a 2 + aux_sym_4185 a 2 + 1 ≤ aux_sym_4185 a 3 := by
  unfold aux_sym_4185
  have h : 1000 ≤ 1000 * (a + 1) := by omega
  set c := 1000 * (a + 1)
  refine ⟨Nat.one_le_pow _ _ (by omega), ?_⟩
  have h2 : 1 ≤ c ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h3 : c ^ 3 = c * c ^ 2 := by ring
  nlinarith

private theorem aux_sym_7553 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem aux_lem_12673 {F : Type} [Field F] {𝒢 : Germ F} {a X L k L' k' : ℕ}
    (h : 𝒢.AuxNs1374 a X L k) (hL : L ≤ L') (hc : L' + aux_sym_4185 a k' ≤ L + aux_sym_4185 a k) :
    𝒢.AuxNs1374 a X L' k' := by
  obtain ⟨hs, ha, hX, hH⟩ := h
  refine ⟨hs, ha.trans hL, hX, fun H aux_sym_8036 hS => hH H aux_sym_8036 ⟨hS.1.trans (aux_sym_7553 hc), ?_⟩⟩
  exact hS.2.trans (Nat.pow_le_pow_right (by omega) (aux_sym_7553 hc))

private theorem eq_of_derivation_lem_439 {K : Type} [Field K] [CharZero K] {s : ℕ} (D : Fin s → Derivation ℚ K K)
    (u : Fin s → K) : aux_sym_7846 D u = (Matrix.of fun a i => D a (u i)).det * ∏ i, (u i)⁻¹ := by
  unfold aux_sym_7846
  rw [← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext a i
  simp [Matrix.mul_diagonal, div_eq_mul_inv]

end AuxNs6570

open AuxNs6570 in
theorem aux_sym_7088 : AuxNs6570 := by
  intro hPL h_step_18731 h_step_14446 h_step_29959 e err hDF F _ _ 𝒢 n a L β Φ hsn hR hβ hΦ hreg
  classical
  obtain ⟨aux_sym_514, hc3⟩ := aux_le_lem_9919 a
  have hsa : 𝒢.s ≤ a := hR.1
  have h_step_2433 : 𝒢.AuxNs1374 a 2 L 2 :=
    aux_lem_12673 hR le_rfl (by have := aux_le_lem_2441 a (show 2 ≤ 3 by norm_num); omega)
  have h_step_12408 : 𝒢.AuxNs1374 a 2 L 0 := aux_lem_12673 hR le_rfl (by simp only [aux_eq_lem_4160]; omega)
  have h_step_37257 : 𝒢.AuxNs1374 a 2 (L + aux_sym_4185 a 2) 2 := aux_lem_12673 hR (by omega) (by omega)
  have h_step_50001 : 𝒢.AuxNs1374 a 2 (L + aux_sym_4185 a 2 + aux_sym_4185 a 2) 0 :=
    aux_lem_12673 hR (by omega) (by simp only [aux_eq_lem_4160]; omega)
  have h_step_29480 := h_step_18731 F 𝒢 a 2 L
  have h_step_15907 : ∀ i, 𝒢.aux_sym_8954 2 L (𝒢.T i) := (h_step_29480.2.1 le_rfl).2
  have h_step_24382 : ∀ s i, 𝒢.aux_sym_8954 2 L (𝒢.D s (𝒢.T i)) := (h_step_29480.2.1 le_rfl).1.2
  have h_step_8167 : ∀ i, 𝒢.T i ∈ 𝒢.z.A := 𝒢.mem
  have h_step_18672 : ∀ s (f : 𝒢.K), 𝒢.aux_sym_8954 2 L f → 𝒢.aux_sym_8954 2 (L + aux_sym_4185 a 2) (𝒢.D s f) :=
    fun s f hf => h_step_29480.2.2.2.2.2.1 f (𝒢.D s) h_step_2433 hf (h_step_24382 s)
  have aux_sym_8159 : ∀ u : Φ, ∃ P : MvPolynomial (Option (Fin 𝒢.s)) ℤ, aux_sym_270 2 (size (L + aux_sym_4185 a 2)) P ∧
      aeval (fun o : Option (Fin 𝒢.s) => o.elim (u : 𝒢.K) 𝒢.T) P = 0 ∧
      aeval (fun o : Option (Fin 𝒢.s) => 𝒢.z.val (o.elim (u : 𝒢.K) 𝒢.T)) (pderiv none P) ≠ 0 := by
    intro u
    refine (h_step_29959 F 𝒢 (Fin 𝒢.s) 𝒢.T).2 a 2 L u h_step_2433 𝒢.basis.1 h_step_15907 (hreg u u.2) fun d hd => ?_
    rw [h_step_29480.2.2.1 d]
    simp [hd]
  choose P h_step_38779 h_step_26150 h_step_13943 using aux_sym_8159
  let x : Fin 𝒢.s ⊕ Φ → F := Sum.elim (fun i => 𝒢.z.val (𝒢.T i)) fun u => 𝒢.z.val (u : 𝒢.K)
  let v : Fin 𝒢.s → Fin 𝒢.s ⊕ Φ → F := fun s =>
    Sum.elim (fun t => if s = t then 1 else 0) fun u => 𝒢.z.val (𝒢.D s (u : 𝒢.K))
  let f : Φ → Option (Fin 𝒢.s) → Fin 𝒢.s ⊕ Φ := fun l o => o.elim (.inr l) .inl
  have hf : ∀ l, Function.Injective (f l) := by
    intro l o₁ o₂ h
    rcases o₁ with _ | t₁ <;> rcases o₂ with _ | t₂
    · rfl
    · exact absurd h (by simp [f])
    · exact absurd h (by simp [f])
    · simp only [f, Option.elim_some, Sum.inl.injEq] at h
      rw [h]
  have hxf : ∀ l, x ∘ f l = fun o : Option (Fin 𝒢.s) => 𝒢.z.val (o.elim (l : 𝒢.K) 𝒢.T) := by
    intro l
    funext o
    cases o <;> rfl
  have hgA : ∀ (l : Φ) (o : Option (Fin 𝒢.s)), o.elim (l : 𝒢.K) 𝒢.T ∈ 𝒢.z.A := by
    intro l o
    cases o with
    | none => exact (hreg l l.2).1
    | some t => exact h_step_8167 t
  have aux_sym_1515 : ∀ (l : Φ) (Q : MvPolynomial (Option (Fin 𝒢.s)) ℤ), aeval (x ∘ f l) Q =
      𝒢.z.val (aeval (fun o : Option (Fin 𝒢.s) => o.elim (l : 𝒢.K) 𝒢.T) Q) := by
    intro l Q
    rw [hxf, (aux_sym_10227 𝒢.z _ (hgA l) Q).2]
    rfl
  have hdiag : ∀ l, aux_sym_100 P l = rename (f l) (P l) := fun _ => rfl
  have hpd : ∀ l o, pderiv (f l o) (aux_sym_100 P l) = rename (f l) (pderiv o (P l)) :=
    fun l o => by rw [hdiag, pderiv_rename (hf l)]
  have h_step_23459 : ∀ (l j : Φ), j ≠ l → pderiv (.inr j) (aux_sym_100 P l) = 0 := by
    intro l j hjl
    apply pderiv_eq_zero_of_notMem_vars
    intro hm
    obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename (f l) (P l) hm)
    cases o with
    | none => exact hjl (Sum.inr_injective ho).symm
    | some t => cases ho
  have aux_sym_6647 : 𝒢.z.val 0 = 0 := aux_sym_290 𝒢.z
  have htan : AuxNs332 (aux_sym_100 P) x v := by
    refine ⟨fun l => ?_, ?_, fun _ _ => rfl, fun s l => ?_⟩
    · rw [hdiag, aeval_rename, aux_sym_1515, h_step_26150, aux_sym_6647]
    · have hM : (Matrix.of fun i j : Φ => aeval x (pderiv (.inr j) (aux_sym_100 P i))) =
          Matrix.diagonal fun i => aeval (x ∘ f i) (pderiv none (P i)) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.of_apply, Matrix.diagonal_apply_eq]
          rw [show (Sum.inr i : Fin 𝒢.s ⊕ Φ) = f i none from rfl, hpd, aeval_rename]
        · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ hij, h_step_23459 i j (Ne.symm hij), map_zero]
      rw [hM, Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      rw [hxf]
      exact h_step_13943 i
    · rw [Fintype.sum_sum_type,
        Finset.sum_eq_single l (fun j _ hj => by rw [h_step_23459 l j hj, map_zero, mul_zero]) (by simp)]
      have hinl : ∀ t, pderiv (Sum.inl t) (aux_sym_100 P l) = rename (f l) (pderiv (some t) (P l)) :=
        fun t => hpd l (some t)
      have hinr : pderiv (Sum.inr l) (aux_sym_100 P l) = rename (f l) (pderiv none (P l)) := hpd l none
      simp only [hinl, hinr, aeval_rename, aux_sym_1515]
      simp only [v, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      set g : Option (Fin 𝒢.s) → 𝒢.K := fun o => o.elim (l : 𝒢.K) 𝒢.T
      have hchain := aux_sym_93 (𝒢.D s) g (P l)
      rw [h_step_26150 l, map_zero, Fintype.sum_option] at hchain
      have h_step_50840 : ∀ t, 𝒢.D s (𝒢.T t) = if s = t then 1 else 0 := 𝒢.dual s
      have hg0 : g none = l := rfl
      have hgs : ∀ t, g (some t) = 𝒢.T t := fun _ => rfl
      simp only [hg0, hgs, h_step_50840, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true] at hchain
      have hA1 := (aux_sym_10227 𝒢.z g (hgA l) (pderiv none (P l))).1
      have hA2 := (aux_sym_10227 𝒢.z g (hgA l) (pderiv (some s) (P l))).1
      have hDA : 𝒢.D s (l : 𝒢.K) ∈ 𝒢.z.A := (h_step_18672 s _ (hreg l l.2)).1
      have := congrArg 𝒢.z.val hchain
      rw [aux_sym_6647, aux_lem_530 𝒢.z (mul_mem hA1 hDA) hA2, aux_lem_585 𝒢.z hA1 hDA] at this
      linear_combination -this
  rcases hDF n β (Fin 𝒢.s) Φ P (by simpa using hsn) (by simpa using hΦ)
    (fun l => ⟨(h_step_38779 l).1.trans (le_trans (by rfl) (by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hβ
        simpa [size] using this)),
      (h_step_38779 l).2.trans (Nat.pow_le_pow_right (by norm_num) (by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hβ
        simpa [size] using this))⟩) F x v htan with hE | h_step_7688
  · exact Or.inl hE
  refine Or.inr fun N ℓ hℓ hfr => ?_
  choose U h_step_11264 h_step_9611 h_step_51093 using hfr
  have h_step_2030 : ∀ (u : Fin 𝒢.s → 𝒢.K) (hu : ∀ i, u i ∈ Φ), aux_sym_7846 𝒢.D u ≠ 0 →
      matrixDetDef_2 x v (fun t => .inr ⟨u t, hu t⟩) = 𝒢.z.val (aux_sym_7846 𝒢.D u) ∧
        matrixDetDef_2 x v (fun t => .inr ⟨u t, hu t⟩) ≠ 0 := by
    intro u hu aux_sym_5952
    have h_step_38996 : ∀ i, 𝒢.aux_sym_8954 2 L (u i) := fun i => hreg _ (hu i)
    have hu0 : ∀ i, u i ≠ 0 := by
      intro i h0
      apply aux_sym_5952
      unfold aux_sym_7846
      exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]
    have hinv : ∀ i, 𝒢.aux_sym_8954 2 (L + 1) (u i)⁻¹ := fun i => (h_step_29480.2.2.2.2.1 (u i) h_step_12408 (h_step_38996 i)).2
    have h_step_7558 : ∀ i, 𝒢.z.val (u i) ≠ 0 := fun i => (h_step_29480.2.2.2.2.1 (u i) h_step_12408 (h_step_38996 i)).1 (hu0 i)
    have h_step_32482 : ∀ b i, 𝒢.aux_sym_8954 2 (L + aux_sym_4185 a 2) (𝒢.D b (u i)) := fun b i => h_step_18672 b _ (h_step_38996 i)
    have h_step_5088 : ∀ b i, (Matrix.of fun b i => 𝒢.D b (u i) / u i) b i ∈ 𝒢.z.A := fun b i => by
      rw [Matrix.of_apply, div_eq_mul_inv]
      exact mul_mem (h_step_32482 b i).1 (hinv i).1
    have heq : matrixDetDef_2 x v (fun t => .inr ⟨u t, hu t⟩) = 𝒢.z.val (aux_sym_7846 𝒢.D u) := by
      unfold matrixDetDef_2 aux_sym_7846
      rw [(det_eq_of_matrix_lem_29 𝒢.z _ h_step_5088).2]
      congr 1
      ext b i
      simp only [Matrix.of_apply, Matrix.map_apply, v, x, Sum.elim_inr, div_eq_mul_inv]
      rw [aux_lem_585 𝒢.z (h_step_32482 b i).1 (hinv i).1, aux_lem_4993 𝒢.z (h_step_38996 i).1 (hinv i).1 (hu0 i)]
    refine ⟨heq, ?_⟩
    let M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K := Matrix.of fun b i => 𝒢.D b (u i)
    have aux_sym_6395 := (h_step_14446 F 𝒢 a 2 (L + aux_sym_4185 a 2) h_step_37257).2.1 (Fin 𝒢.s) M (by simpa using hsa)
      fun b i => h_step_32482 b i
    have hJ' := aux_sym_5952
    rw [eq_of_derivation_lem_439] at hJ'
    have h_step_5008 : 𝒢.z.val M.det ≠ 0 :=
      ((h_step_18731 F 𝒢 a 2 (L + aux_sym_4185 a 2 + aux_sym_4185 a 2)).2.2.2.2.1 _ h_step_50001 aux_sym_6395.1).1 (left_ne_zero_of_mul hJ')
    have aux_sym_8200 := aux_lem_14696 𝒢.z Finset.univ (fun i => (u i)⁻¹) fun i _ => (hinv i).1
    rw [heq, eq_of_derivation_lem_439, aux_lem_585 𝒢.z aux_sym_6395.1.1 aux_sym_8200.1, aux_sym_8200.2]
    refine mul_ne_zero h_step_5008 (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    rw [aux_lem_4993 𝒢.z (h_step_38996 i).1 (hinv i).1 (hu0 i)]
    exact inv_ne_zero (h_step_7558 i)
  let B := {I : Fin 𝒢.s → Fin 𝒢.s ⊕ Φ // matrixDetDef_2 x v I ≠ 0}
  let c : aux_sym_9762 F → B := fun w => ⟨fun t => .inr ⟨U w t, h_step_11264 w t⟩, (h_step_2030 (U w) (h_step_11264 w) (h_step_9611 w)).2⟩
  have hxB : ∀ (I : B) t, x (I.1 t) ≠ 0 := by
    intro I t h0
    apply I.2
    unfold matrixDetDef_2
    exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [h0]
  have key := AuxNs2419.finrank_log_le_of_number_field_lem_40 hPL (fun I : B => matrixDetDef_2 x v I.1)
    (fun (I : B) t => x (I.1 t)) (fun I => I.2) hxB c N ℓ hℓ fun w => by
      have h := h_step_51093 w
      rw [← (h_step_2030 (U w) (h_step_11264 w) (h_step_9611 w)).1] at h
      exact h
  have hF := h_step_7688 (fun w => (c (.inl w)).1) (fun w => (c (.inr w)).1) (fun w => (c _).2)
    fun w => (c _).2
  change _ ≤ 1 / 2 ^ β * ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) + _ at hF
  have aux_sym_6822 : aux_sym_5267 (fun I : B => matrixDetDef_2 x v I.1) (fun (I : B) t => x (I.1 t))
      (fun w => c (.inl w)) (fun w => c (.inr w)) = aux_sym_5267 (matrixDetDef_2 x v) (fun I s => x (I s))
      (fun w => (c (.inl w)).1) (fun w => (c (.inr w)).1) := rfl
  linarith

end aux_sym_5167.V.AuxNs1303
