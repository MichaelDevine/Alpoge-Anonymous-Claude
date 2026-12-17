import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyDefs8
import Proofs.Matrix.MatrixComplexFinset17
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq7
import Proofs.Matrix.MatrixComplexFinsetEq
set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_10572
open Matrix Complex aux_sym_9078 aux_sym_9078.AuxNs6879 aux_sym_9078.aux_sym_918 aux_sym_2832.aux_sym_7288
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_178 aux_sym_106 aux_sym_10798 aux_sym_3191)
variable {g r M : ℕ}

theorem aux_eq_lem_15451 {T : aux_sym_3628 (g + r)} (h : T.IsSymm) (a : AuxStruct24 (g + r)) (N : ℚ) :
    (aux_sym_376 T fun i => (a i : ℚ) / N) = aux_sym_8766 T ((N : ℂ)⁻¹ • aux_sym_7755 a) := by
  rw [show (N : ℂ)⁻¹ • aux_sym_7755 a = fun i => (((a i : ℚ) / N : ℚ) : ℂ) from funext fun i => by simp [aux_eq_lem_4516, div_eq_inv_mul], aux_sym_376,
    sum_eq_of_complex_lem_75 h _ (fun n j => Fin.addCases (fun i => (n i : ℂ)) (fun _ => 0) j + -(((a (.inr j) : ℚ) / N : ℚ) : ℂ))
      (fun n => funext fun i => (congrArg (· + _) (Fin.addCases_left i)).trans (sub_eq_add_neg _ _).symm)
      fun n => funext fun i => (congrArg (· + _) (Fin.addCases_right i)).trans (zero_add _)]
  refine tsum_congr fun n => congrArg ex ((sub_eq_add_neg _ _).trans (congrArg (HAdd.hAdd _) ?_))
  rw [← neg_div, ← neg_dotProduct]
  exact congrArg₂ (fun x y : Fin (g + r) → ℂ => x ⬝ᵥ y / 2) (funext fun j => neg_neg _) rfl
theorem aux_eq_lem_6295 (i : aux_sym_6975 g) : aux_sym_7858 g r (.inl i) = Sum.map (Fin.castAdd r) (Fin.castAdd r) i := by cases i <;> rfl
theorem aux_eq_lem_12291 (η : AuxStruct24 g) (x : aux_sym_6975 g ⊕ (Fin r ⊕ Fin r)) : aux_decl_220 η (aux_sym_7858 g r x) = Sum.elim η 0 x :=
  congrArg (Sum.elim η 0) ((aux_sym_7858 g r).symm_apply_apply x)
theorem aux_eq_lem_1622 (η : AuxStruct24 g) : aux_sym_5409 (aux_decl_220 (r := r) η) = η := funext fun i => (congrArg (aux_decl_220 η) (aux_eq_lem_6295 i).symm).trans (aux_eq_lem_12291 η _)
theorem aux_eq_zero_lem_541 (η : AuxStruct24 g) : aux_sym_255 (aux_decl_220 (r := r) η) = 0 := funext fun j => aux_eq_lem_12291 η (.inr (.inr j))
theorem aux_eq_zero_lem_2101 (η : AuxStruct24 g) : aux_sym_246 (aux_decl_220 (r := r) η) = 0 := funext fun j => aux_eq_lem_12291 η (.inr (.inl j))
theorem aux_eq_zero_lem_1020 {κ : Type} {a : κ → ℤ} (h : a = 0) : aux_sym_7755 a = 0 := by rw [h, map_zero]
theorem aux_eq_lem_3245 {T : aux_sym_3628 (g + r)} (h : T.IsSymm) {a : AuxStruct24 (g + r)} (e : aux_sym_255 a = 0) (N : ℚ) :
    (aux_sym_376 T fun i => (a i : ℚ) / N) = aux_sym_5344 (aux_sym_358 T) fun i => ((aux_sym_5409 a i : ℤ) : ℚ) / N := (aux_eq_lem_15451 h a N).trans (complex_lem_86 T e N)

theorem aux_lem_14703 : auxDef_1105 := by
  intro g r h h0 T hT
  have hc : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have u : ∀ a : AuxStruct24 (g + r), (aux_sym_376 T fun i => (a i : ℚ) / (2 * h)) = aux_sym_8766 T (((2 * h : ℕ) : ℂ)⁻¹ • aux_sym_7755 a) := fun a =>
    (aux_eq_lem_15451 hT.1 a _).trans (by push_cast; rfl)
  have h1 : ∀ m : AuxStruct24 g, aux_sym_5409 (aux_sym_7755 (aux_decl_220 (r := r) m)) = aux_sym_7755 m := fun m => congrArg aux_sym_7755 (aux_eq_lem_1622 m)
  have h2 : ∀ m : AuxStruct24 g, aux_sym_255 (aux_sym_7755 (aux_decl_220 (r := r) m)) = 0 := fun m => aux_eq_zero_lem_1020 (aux_eq_zero_lem_541 m)
  have h3 : ∀ m : AuxStruct24 g, aux_sym_246 (aux_sym_7755 (aux_decl_220 (r := r) m)) = 0 := fun m => aux_eq_zero_lem_1020 (aux_eq_zero_lem_2101 m)
  refine ⟨?_, fun a => ?_, fun a n => ?_, fun a j => ?_, fun a b c d y e => ?_, fun a => ?_⟩
  · simp only [aux_eq_lem_3245 hT.1 (aux_eq_zero_lem_541 _), aux_eq_lem_1622]
    exact (aux_sym_9078.aux_sym_10572.aux_lem_19106 g h h0 _ hT.2).1
  all_goals simp only [u, aux_sym_8482 h0]
  · rw [map_neg, smul_neg, eq_of_complex_lem_1068]
  · rw [map_add, complex_eq_lem_731, smul_add, smul_smul, show ((2 * h : ℕ) : ℂ)⁻¹ * ((2 * h : ℤ) : ℂ) = 1 by push_cast; field_simp,
      one_smul, eq_of_complex_lem_19 T _ (h1 n) (h2 n), aux_eq_lem_3091, aux_sym_9078.aux_sym_10572.aux_eq_lem_1337, aux_sym_10798]
    congr 2; push_cast; field_simp; ring
  · rw [low, of_complex_lem_670, aux_sym_10798]
    congr 2; push_cast; field_simp; ring
  · simp only [map_add, smul_add]
    rw [complex_sum_eq_lem_34 hT.2 h1 h2 h3 (y := ((2 * h : ℕ) : ℂ)⁻¹ • aux_sym_7755 y) (by
      simp only [← smul_add, ← map_add]; rw [add_assoc _ y, ← two_smul ℤ y, e, map_zero, smul_zero])]
    refine Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_
    rw [aux_eq_lem_3684, aux_sym_9078.aux_sym_10572.aux_eq_lem_1337, aux_sym_10798]; congr 1; push_cast; field_simp; ring
  · exact complex_ne_zero_lem_14 hT.2 h1 h2 h3 _

theorem aux_sym_1626 {T : aux_sym_3628 (g + r)} (h : T.IsSymm) {N : ℕ} (h0 : 0 < N) {a b : AuxStruct24 (g + r)}
    (d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ a i - b i) (e : aux_sym_255 a = aux_sym_255 b) :
    (aux_sym_376 T fun i => (a i : ℚ) / N) = aux_sym_376 T fun i => (b i : ℚ) / N := by
  rw [aux_eq_lem_15451 h, aux_eq_lem_15451 h, Rat.cast_natCast, complex_eq_lem_25 T h0 d e]
def aux_sym_7281 (k : aux_sym_3063 g r M) : AuxStruct24 (g + r) := Sum.elim (Fin.addCases (fun i => aux_sym_2291 k.2 (.inl i)) fun _ => 0)
  (Fin.addCases (fun i => aux_sym_2291 k.2 (.inr i)) fun j => k.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then -M else 0)
theorem aux_sym_2649 (h : 0 < M) (T : aux_sym_3628 (g + r)) (k : aux_sym_3063 g r M) : aux_sym_2832.co M T k = aux_sym_376 T fun i => (aux_sym_7281 k i : ℚ) / M := by
  refine congrArg (aux_sym_376 T) (funext fun i => ?_)
  obtain ⟨o, c⟩ := k
  rcases i with i | i <;> induction i using Fin.addCases <;> simp only [aux_sym_7281, Sum.elim_inl, Sum.elim_inr, Fin.addCases_left,
    Fin.addCases_right, aux_sym_2291, Int.cast_natCast, Int.cast_zero, zero_div]
  cases o
  · simp
  · simp only [Option.elim]
    split_ifs <;> simp [h.ne']
theorem aux_eq_zero_lem_1866 (k : aux_sym_3063 g r M) : aux_sym_246 (aux_sym_7281 k) = 0 := funext fun j => by simp [aux_sym_7281]
theorem aux_eq_zero_lem_1362 (c : aux_sym_6119 g M) : aux_sym_255 (aux_sym_7281 (r := r) (none, c)) = 0 := funext fun j => by simp [aux_sym_7281]
theorem aux_eq_lem_8092 (L : ℕ) (c₀ : aux_sym_6119 g M) (T : aux_sym_3628 (g + r)) (a : AuxStruct24 (g + r)) :
    aux_sym_2578 L c₀ T a = (aux_sym_376 T fun i => (a i : ℚ) / (4 * L : ℕ)) / aux_sym_2832.co M T (none, c₀) := by rw [aux_sym_2578, Nat.cast_mul, Nat.cast_ofNat]

theorem aux_ne_zero_lem_781 (M0 : 0 < M) (c₀ : aux_sym_6119 g M) {u : ℕ → AuxNs196 (g + r) ℤ} (hu : AuxNs1940 (2 * M) (aux_sym_8626 (u (2 * M ^ 2))) 1) :
    ∃ k : ℕ, ∀ σ T T', RingHomComplexStruct2 σ T T' u → aux_sym_2832.co M T (none, c₀) ≠ 0 → (AuxNs1940 (2 * M ^ 2) (u (2 * M ^ 2)) 1 → aux_sym_7288.aux_sym_9820 M ^ k = 1) ∧
      ∀ L N : ℕ, 0 < N → 32 * L ^ 2 ∣ N → ∀ a, σ (aux_sym_2578 L c₀ T a) = aux_sym_7288.aux_sym_9820 M ^ k * aux_sym_2578 L c₀ T' (u N *ᵥ a) := by
  obtain ⟨n, hn⟩ := aux_sym_9078.aux_sym_10572.aux_eq_lem_3646 hu (aux_sym_5409 (aux_sym_7281 (r := r) (none, c₀)))
  obtain ⟨k, hk⟩ := AuxNs2418.aux_eq_lem_9488 M0 (-aux_sym_251 n (aux_sym_5409 (aux_sym_7281 (r := r) (none, c₀))))
  refine ⟨k, fun σ T T' m n0 => ?_⟩
  obtain ⟨κ, h_step_15108, hκ⟩ := m.val
  have e1 := hκ M _ (by positivity) dvd_rfl (aux_sym_7281 (none, c₀))
  rw [← aux_sym_2649 M0] at e1
  have e2 : aux_sym_2832.co M T' (none, c₀) = aux_sym_7288.aux_sym_9820 M ^ k * aux_sym_376 T' fun i => ((u (2 * M ^ 2) *ᵥ aux_sym_7281 (none, c₀)) i : ℚ) / M := by
    rw [aux_sym_2649 M0, aux_eq_lem_3245 m.tgt.1 (aux_eq_zero_lem_1362 _), aux_eq_lem_3245 m.tgt.1 ((aux_eq_lem_8250 (m.row _) _).trans (aux_eq_zero_lem_1362 _)),
      (aux_eq_lem_9233 (aux_eq_zero_lem_1866 _) (aux_eq_zero_lem_1362 _)).trans hn, aux_sym_9078.aux_sym_10572.aux_lem_19765 _ _ _ M0, aux_sym_7288.aux_sym_9820, hk, ← mul_assoc, ← aux_lem_32162, Int.cast_neg, neg_div, neg_add_cancel, aux_eq_lem_5043, one_mul]
  have z0 : aux_sym_7288.aux_sym_9820 M ^ k ≠ 0 := pow_ne_zero _ (aux_ne_zero_lem_866 _)
  have n1 := right_ne_zero_of_mul (e1.symm.trans_ne ((map_ne_zero σ).2 n0))
  refine ⟨fun h => ?_, fun L N aux_sym_3759 d a => ?_⟩
  · rw [aux_sym_2649 M0, aux_sym_1626 m.tgt.1 M0 (AuxNs2418.aux_lem_5515 h _) (aux_eq_lem_8250 (m.row _) _).symm] at e2
    exact (mul_eq_right₀ n1).1 e2.symm
  · rw [aux_eq_lem_8092, aux_eq_lem_8092, map_div₀, hκ (4 * L) N aux_sym_3759 (by convert d using 1; ring), e1, e2]
    field_simp

theorem aux_lem_17430 (aux_sym_9404 : aux_sym_7922) (aux_sym_8244 : matrixRingHomComplexDef_8) : auxDef_5434 := by
  rintro g r M ⟨⟨q, hq⟩, lw, -⟩ c₀ γ hγ aux_sym_10046
  obtain ⟨c, 𝒯, G, -⟩ := lw g (.inl rfl)
  have B := aux_sym_9404 g r M c 𝒯 G
  have P := ((B.mem γ).1 hγ).1
  have c2 := AuxNs2418.aux_lem_9050 ⟨32 * q, by omega⟩ aux_sym_10046 ((B.aux_sym_6874 γ hγ).1.imp_right And.right)
  have aux_sym_10146 : AuxNs1940 32 (aux_sym_8626 γ.1) 1 := aux_sym_7137 ⟨4 * q, by omega⟩ c2
  have aux_sym_4960 := SymplecticGroup.mem_iff'.1 γ.2
  have row := fun j => aux_eq_lem_10974 γ (P j)
  obtain ⟨k, hk⟩ := aux_ne_zero_lem_781 G.aux_sym_5190.1 c₀ (u := fun _ => γ.1) c2
  refine ⟨⟨hγ, aux_sym_10146⟩, fun L => ⟨aux_sym_10146, by rw [aux_sym_4960]; exact aux_sym_7878 _ _, fun j => ⟨row j, fun i =>
    Dvd.dvd.trans ⟨4 * q, by omega⟩ ((B.aux_sym_6874 γ hγ).2 i j)⟩⟩, k, fun T hT n0 L h_step_43083 => ?_⟩
  have m := (aux_sym_8244 g r).2 γ P aux_sym_10046 T hT
  obtain ⟨z, h⟩ := hk _ _ _ m n0
  have h1 : ∀ a, aux_sym_2578 L c₀ T a = _ := h L _ (by positivity) dvd_rfl
  refine ⟨h1, fun c => funext fun a => ?_⟩
  rw [h1, z (aux_sym_7137 ⟨16 * L ^ 2, by ring⟩ c), one_mul, aux_eq_lem_8092, aux_eq_lem_8092,
    aux_sym_1626 m.tgt.1 (N := 4 * L) (by omega) (AuxNs2418.aux_lem_5515 (aux_sym_7137 ⟨M ^ 2, by ring⟩ c) a) (aux_eq_lem_8250 row a).symm]

theorem aux_lem_23244 (aux_sym_9404 : aux_sym_7922) (aux_sym_7426 : auxDef_5661) (aux_sym_8244 : matrixRingHomComplexDef_8) : ringHomComplexDef_50 := by
  rintro g r M ⟨⟨q, hq⟩, lw, -⟩ σ c₀ T hT T' hT' h0 hz hr
  obtain ⟨c, 𝒯, G, -⟩ := lw g (.inl rfl)
  have B := aux_sym_9404 g r M c 𝒯 G
  have M0 := G.aux_sym_5190.1
  have p2 : 0 < 2 * M ^ 2 := by positivity
  obtain ⟨τ₁, u₀, mk, k, aux_sym_5336, aux_sym_5555⟩ := G.aux_sym_7594 σ _ hT.2
  have aux_sym_9236 := aux_lem_18636 p2 (k := k) (by
    push_cast; exact aux_sym_5555.symm.trans (show σ (aux_sym_9078.aux_sym_9820 M) = aux_sym_9078.aux_sym_9820 M by rw [aux_sym_9078.aux_sym_10572.aux_eq_lem_5501, map_pow]; exact congrArg (· ^ 4) hz))
  obtain ⟨T₁, u, m, -, u1, aux_sym_8753⟩ := aux_sym_7426 g r σ T τ₁ u₀ hT mk _ p2
  obtain ⟨s, -, hs⟩ := m.mul _ p2
  have cl := aux_sym_139 (((u1 _).trans aux_sym_5336).symm.subst (motive := (AuxNs1940 (2 * M ^ 2) · 1)) (aux_lem_365 aux_sym_9236)) (m.row _) aux_sym_8753 hs
  obtain ⟨κ, h_step_15108, hκ⟩ := m.val
  have n1 : ∀ c, σ (aux_sym_2832.co M T c) = κ * aux_sym_2832.co M T₁ c := fun c => by
    rw [aux_sym_2649 M0, aux_sym_2649 M0, hκ M _ p2 dvd_rfl, aux_sym_1626 m.tgt.1 M0 (cl.aux_sym_317 (aux_eq_zero_lem_1866 c)) (aux_eq_lem_8250 (m.row _) _)]
  have aux_sym_7014 : aux_sym_2832.co M T₁ (none, c₀) ≠ 0 := right_ne_zero_of_mul ((n1 _).symm.trans_ne ((map_ne_zero σ).2 h0))
  have aux_sym_619 : aux_sym_2832.co M T' (none, c₀) ≠ 0 := fun z => by simpa [F.aux_sym_138, h0, z] using hr (none, c₀)
  obtain ⟨γ, hγ, rfl⟩ := B.sep T₁ m.tgt T' hT' ⟨_, div_ne_zero aux_sym_619 aux_sym_7014, funext fun c => by
    have := hr c
    rw [F.aux_sym_138, F.aux_sym_138, map_div₀, n1, n1, mul_div_mul_left _ _ h_step_15108] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, this, div_mul_cancel₀ _ aux_sym_619]⟩
  obtain ⟨ε, e0, e1, e2, aux_sym_755⟩ : ∃ ε : aux_sym_5458 (g + r), AuxNs3229 ε ∧ AuxNs1940 (2 * M) (aux_sym_8626 ε.1) 1 ∧ aux_sym_47 γ.1 T₁ = aux_sym_47 ε.1 T₁ ∧
      ∀ i j, (M : ℤ) ∣ ε.1 (aux_sym_7858 g r (.inl i)) (.inr (Fin.natAdd g j)) := by
    obtain a | ⟨rfl, a⟩ := (B.aux_sym_6874 γ hγ).1
    · exact ⟨γ, ((B.mem γ).1 hγ).1, a, rfl, (B.aux_sym_6874 γ hγ).2⟩
    · exact ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, fun j => j.elim0, aux_lem_8107 a, (aux_sym_7709 _ _).symm, fun _ j => j.elim0⟩
  rw [e2]
  have aux_sym_1112 : RingHomComplexStruct2 σ T (aux_sym_47 ε.1 T₁) fun N => ε.1 * u N :=
    ((aux_sym_8244 g r).1 _ _ _ _ m).2.1 _ _ _ ((aux_sym_8244 g r).2 ε e0 (aux_sym_7137 ⟨32 * q, by omega⟩ e1) T₁ m.tgt)
  have c2 : AuxNs1940 (2 * M) (aux_sym_8626 (ε.1 * u (2 * M ^ 2))) 1 := aux_sym_10467 (aux_sym_7137 (N' := 2 * M ^ 2) ⟨M, by ring⟩
    fun i j => cl.mul ε.1 (aux_sym_6129 g r i) fun x => (aux_lem_33221 j x).1) e1
  obtain ⟨k, hk⟩ := aux_ne_zero_lem_781 M0 c₀ (u := fun N => ε.1 * u N) c2
  refine ⟨_, aux_sym_1112, k, fun L N aux_sym_3759 hN => ⟨fun z => ?_, (hk _ _ _ aux_sym_1112 h0).2 L N aux_sym_3759 hN⟩⟩
  have h_step_43083 := Nat.pos_of_dvd_of_pos hN aux_sym_3759
  have x : AuxNs1940 32 (ε.1 * u N) (ε.1 * u (2 * M ^ 2)) := aux_sym_10467 (aux_lem_27892 (aux_sym_1112.aux_sym_6375 _ _ aux_sym_3759 ((dvd_mul_right _ _).trans hN)))
    (aux_sym_1112.aux_sym_6375 _ _ p2 ⟨4 * q * M, by rw [hq]; ring⟩)
  obtain ⟨t, s1, s2⟩ := aux_sym_1112.mul _ h_step_43083
  have y := aux_lem_27892 (aux_sym_1112.aux_sym_6375 _ _ aux_sym_3759 hN)
  have e : aux_sym_10798 (2 * L) 1 = ex (1 / (32 * L ^ 2 : ℕ)) := congrArg ex (by push_cast; ring)
  rw [e] at z
  have y' : AuxNs1940 (32 * L ^ 2) (ε.1 * u N)ᵀ (ε.1 * u (32 * L ^ 2))ᵀ := fun i j => y j i
  refine ⟨aux_sym_10467 (fun i j => x (aux_sym_6129 g r i) (aux_sym_6129 g r j)) (aux_sym_7137 ⟨4 * q, by omega⟩ c2),
    aux_sym_10467 (aux_sym_10034 (aux_sym_10034 y' (aux_sym_7878 _ _)) y) (aux_sym_10467 s2 (aux_lem_19884 (aux_lem_18636 h_step_43083 (s1.symm.trans z)) _)),
    fun j => ⟨aux_sym_1112.row N j, fun i => ?_⟩⟩
  obtain ⟨a, ha⟩ := x (aux_sym_7858 g r (.inl i)) (.inr (Fin.natAdd g j))
  obtain ⟨b, hb⟩ := cl.mul ε.1 (aux_sym_7858 g r (.inl i)) (x := .inr (Fin.natAdd g j)) fun _ => Sum.inr_ne_inl
  obtain ⟨d, hd⟩ := aux_sym_755 i j
  rw [Matrix.sub_apply] at ha
  have hq' : (M : ℤ) = 64 * q := by omega
  push_cast at ha hb
  exact ⟨2 * a + 8 * q * M * b + 4 * q * d, by linear_combination ha + hb + hd + (2 * M * b + d) * hq'⟩

end aux_sym_2832.aux_sym_10572
