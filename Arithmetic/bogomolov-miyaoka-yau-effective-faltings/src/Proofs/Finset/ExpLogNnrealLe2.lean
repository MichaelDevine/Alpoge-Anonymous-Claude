import Proofs.General.AuxLemmas933

namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

variable {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n)

private theorem aux_le_lem_6286 (hU : L.AuxNs220) : 0 ≤ L.x :=
  le_trans (Nat.cast_nonneg _) hU.size.2.2.2

private theorem aux_le_lem_254 (hU : L.AuxNs220) : 0 ≤ L.J := by
  have hx := aux_le_lem_6286 L hU
  have hH := hU.size.2.2.1
  have hpos : (0 : ℝ) ≤ (L.U : ℝ) ^ 36 := by positivity
  have := mul_nonneg hpos (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem aux_le_lem_678 (hU : L.AuxNs220) : 3 * L.x ≤ L.J := by
  have hx := aux_le_lem_6286 L hU
  have hH := hU.size.2.2.1
  have h_step_40367 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.aux_sym_9825.1
  have h3 : (3 : ℝ) ≤ (L.U : ℝ) ^ 36 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem aux_le_lem_3786 (hU : L.AuxNs220) : 0 ≤ L.κ₁ := by
  have h := hU.lam.2.1
  have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 / 3 := by positivity
  have : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
  unfold aux_sym_1884.κ₁
  linarith

private theorem aux_le_lem_10118 (hU : L.AuxNs220) : 0 ≤ L.aux_sym_7170 := by
  have := aux_le_lem_254 L hU
  unfold aux_sym_1884.aux_sym_7170
  positivity

private theorem aux_lem_201 (hB : AuxNs5493) (hU : L.AuxNs220) {z : ℝ} {a : Unit × Fin n → NNReal}
    {D D' : ℝ} {c c' : ℕ} (hD : D ≤ D') (hc : c ≤ c')
    (h : L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.AuxStruct4)) a D c) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.AuxStruct4)) a D' c' := by
  have hh : 0 ≤ L.h := by
    have := aux_le_lem_254 L hU
    unfold aux_sym_1884.h
    positivity
  have hcast : (c : ℝ) * L.h ≤ (c' : ℝ) * L.h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hh
  exact (((hB L hU).2 _ _).2 _ _ _ h).1 D' c' (by linarith) hc

private theorem aux_lem_18855 (P : A.aux_sym_7730) : AuxNs6901 P fun _ _ : Unit => (1 : A.AuxStruct4) := by
  unfold AuxNs6901 AuxNs564
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this

private theorem aux_le_lem_1182 (K a b a' : ℕ) (hK : 5 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a + b ≤ a') :
    K * a - 5 + (K * b - 5) + 5 ≤ K * a' - 5 := by
  have h1 : K * a + K * b ≤ K * a' := by rw [← mul_add]; exact Nat.mul_le_mul_left _ h
  have h2 : 5 ≤ K * b := le_trans hK (Nat.le_mul_of_pos_right _ hb)
  have h3 : 5 ≤ K * a := le_trans hK (Nat.le_mul_of_pos_right _ ha)
  omega

private theorem aux_le_lem_10 (p j : ℕ) :
    (p + 1) ^ (j + 1) + (p + 1) ^ j ≤ (p + 1 + 1) ^ (j + 1) := by
  have : (p + 1) ^ j ≤ (p + 1 + 1) ^ j := Nat.pow_le_pow_left (by omega) _
  calc (p + 1) ^ (j + 1) + (p + 1) ^ j = (p + 1 + 1) * (p + 1) ^ j := by ring
    _ ≤ (p + 1 + 1) * (p + 1 + 1) ^ j := Nat.mul_le_mul_left _ this
    _ = (p + 1 + 1) ^ (j + 1) := by ring

private theorem aux_le_lem_100 (p : ℕ) (j : Fin n) :
    6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * n * (p + 1) ^ n := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hj : (p + 1) ^ ((j : ℕ) + 1) ≤ (p + 1) ^ n := Nat.pow_le_pow_right (by omega) j.isLt
  calc 6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * (p + 1) ^ ((j : ℕ) + 1) := Nat.sub_le _ _
    _ ≤ 6 * (p + 1) ^ n := Nat.mul_le_mul_left _ hj
    _ ≤ 6 * (n * (p + 1) ^ n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hn)
    _ = 6 * n * (p + 1) ^ n := by ring

private theorem aux_le_lem_2394 (hB : AuxNs5493) (hD : logDef_121) (hU : L.AuxNs220) (hN : 2 ≤ L.N)
    (p : ℕ) : 6 * n * (p + 1) ^ n ≤ L.U → ∀ (z : ℝ) (j : Fin n), 2 ^ p * (10 * L.x) ≤ z →
    z ≤ 2 * L.J → (∀ z' ∈ aux_sym_1884.aux_sym_10276 L.x p z, L.Base z') →
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.AuxStruct4)) (Pi.single ((), j) 1)
      (((j : ℕ) + 1) * L.κ₁ * z) (6 * (p + 1) ^ ((j : ℕ) + 1) - 5) := by
  have hx := aux_le_lem_6286 L hU
  have hκ := aux_le_lem_3786 L hU
  induction p with
  | zero =>
    intro _ z j hz _ h_step_38439
    have hz' : 10 * L.x ≤ z := by simpa using hz
    have hmem : z ∈ aux_sym_1884.aux_sym_10276 L.x 0 z := by simp [aux_sym_1884.aux_sym_10276]
    have hb := (hB L hU).1 z (by linarith) (h_step_38439 z hmem) j
    rw [show 6 * (0 + 1) ^ ((j : ℕ) + 1) - 5 = 1 by simp]
    exact aux_lem_201 L hB hU (mul_nonneg (mul_nonneg (by positivity) hκ) (by linarith)) le_rfl hb
  | succ p ih =>
    intro hp z j hz hzJ h_step_38439
    have hp' : 6 * n * (p + 1) ^ n ≤ L.U :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hp
    have h_step_27059 := aux_le_lem_678 L hU
    have aux_sym_5406 : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    have hq : 10 * L.x ≤ 2 ^ p * (10 * L.x) := le_mul_of_one_le_left (by linarith) aux_sym_5406
    have hz2 : 2 ^ p * (10 * L.x) ≤ z / 2 := by rw [pow_succ] at hz; linarith
    have hm : ((aux_sym_1884.aux_sym_199 z : ℕ) : ℝ) ≤ Real.exp (z / 2) :=
      Nat.floor_le (Real.exp_pos _).le
    have aux_sym_5417 : Real.log (aux_sym_1884.aux_sym_199 z) ≤ z / 2 := by
      rcases Nat.eq_zero_or_pos (aux_sym_1884.aux_sym_199 z) with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]; linarith
      · calc Real.log (aux_sym_1884.aux_sym_199 z) ≤ Real.log (Real.exp (z / 2)) :=
            Real.log_le_log (by exact_mod_cast h) hm
          _ = z / 2 := Real.log_exp _
    have h_step_46413 : 0 ≤ Real.log (aux_sym_1884.aux_sym_199 z) := Real.log_natCast_nonneg _
    have ih₁ := ih hp' (z / 2 + 3 * L.x) j (by linarith) (by linarith) fun z' hz' =>
      h_step_38439 z' (by simp only [aux_sym_1884.aux_sym_10276, Finset.mem_union]; exact Or.inl hz')
    have ih₂ : ∀ i : Fin n, (i : ℕ) + 1 = j →
        L.Lift (fun _ : Unit => z - Real.log (aux_sym_1884.aux_sym_199 z)) (fun _ _ : Unit => (1 : A.AuxStruct4))
          (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (aux_sym_1884.aux_sym_199 z)))
          (6 * (p + 1) ^ (j : ℕ) - 5) := by
      intro i hi
      have := ih hp' (z - Real.log (aux_sym_1884.aux_sym_199 z)) i (by linarith) (by linarith)
        fun z' hz' =>
          h_step_38439 z' (by simp only [aux_sym_1884.aux_sym_10276, Finset.mem_union]; exact Or.inr hz')
      rwa [hi] at this
    have aux_sym_5024 := aux_le_lem_1182 6 _ _ _ (by omega)
      (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)) (aux_le_lem_10 p j)
    have hUc := le_trans (aux_le_lem_100 (p + 1) j) hp
    have hd := hD L hU z j _ _ hN (by linarith) hzJ (le_trans aux_sym_5024 hUc) ih₁ ih₂
    exact aux_lem_201 L hB hU le_rfl aux_sym_5024 hd

private theorem aux_eq_zero_lem_2142 : aux_sym_3699 (n := n) (fun _ : Unit => (0 : ℕ)) = 0 := by
  funext q
  simp [aux_sym_3699]

private theorem aux_lem_18430 (k : ℕ) (hk : k < n) :
    aux_sym_3699 (n := n) (fun _ : Unit => k + 1) = Pi.single ((), (⟨k, hk⟩ : Fin n)) 1 := by
  funext q
  rcases q with ⟨u, i⟩
  simp [aux_sym_3699, Pi.single_apply, Fin.ext_iff]

theorem aux_lem_817 : auxDef_13265 := by
  intro hB hD A n L hU p z hN hp hz hzJ h_step_38439 j hj
  have hx := aux_le_lem_6286 L hU
  have aux_sym_5952 := aux_le_lem_254 L hU
  have h_step_18726 : 0 ≤ z := le_trans (by positivity) hz
  have h_step_19785 := aux_le_lem_10118 L hU
  unfold aux_sym_1884.aux_sym_6479
  rcases Nat.eq_zero_or_pos j with rfl | h_step_32107
  · rw [aux_eq_zero_lem_2142]
    have h0 := ((hB L hU).2 (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.AuxStruct4))).1
      fun P => aux_lem_18855 P
    refine aux_lem_201 L hB hU ?_ (Nat.zero_le _) h0
    push_cast
    have : (0 : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.aux_sym_7170 := by positivity
    push_cast at this
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk : k < n := by omega
    rw [aux_lem_18430 k hk]
    have h := aux_le_lem_2394 L hB hD hU hN p hp z ⟨k, hk⟩ hz hzJ h_step_38439
    refine aux_lem_201 L hB hU ?_ (aux_le_lem_100 p ⟨k, hk⟩) h
    have aux_sym_11025 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have h_step_9951 : 2 * n ≤ 6 * n * (p + 1) ^ n :=
      calc 2 * n ≤ 6 * n * 1 := by omega
        _ ≤ 6 * n * (p + 1) ^ n := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
    have hC : (2 * n : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast h_step_9951
    have key : ((k : ℝ) + 1) * z ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J :=
      calc ((k : ℝ) + 1) * z ≤ n * (2 * L.J) := mul_le_mul aux_sym_11025 hzJ h_step_18726 (Nat.cast_nonneg _)
        _ = (2 * n) * L.J := by ring
        _ ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J := mul_le_mul_of_nonneg_right hC aux_sym_5952
    have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
    have aux_sym_4918 := mul_le_mul_of_nonneg_right key hl
    have e1 : (((⟨k, hk⟩ : Fin n) : ℕ) + 1 : ℝ) * L.κ₁ * z =
        L.S.κ * (((k + 1 : ℕ) : ℝ) * z) + ((k : ℝ) + 1) * z * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold aux_sym_1884.κ₁
      push_cast
      ring
    have e2 : ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.aux_sym_7170 =
        ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold aux_sym_1884.aux_sym_7170
      ring
    rw [e1, e2]
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
