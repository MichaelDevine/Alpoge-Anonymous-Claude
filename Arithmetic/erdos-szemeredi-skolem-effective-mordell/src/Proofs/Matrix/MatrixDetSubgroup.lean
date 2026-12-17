module
public import Proofs.MvPolynomial.MvpolyPolyMatrix89

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix

variable {g : ℕ}

private def aux_decl_407 (g : ℕ) : Subgroup (symplecticGroup (Fin g) ℤ) :=
  Subgroup.closure {γ : symplecticGroup (Fin g) ℤ | γ.1 = J (Fin g) ℤ ∨
      (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ.1 = fromBlocks 1 B 0 1) ∨
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ γ.1 = fromBlocks U 0 0 (U⁻¹)ᵀ}

private def matrixDef_106 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 S 0 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp [hS], by simp⟩⟩

private def matrixDef_217 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 0 S 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp [hS], by simp, by simp⟩⟩

private def matrixDef (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks U 0 0 Vᵀ, SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp, by
    rw [← transpose_mul, mul_eq_one_comm.1 h]; simp⟩⟩

private lemma mem_of_matrix_lem_45 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    matrixDef_106 S hS ∈ aux_decl_407 g :=
  Subgroup.subset_closure (Or.inr (Or.inl ⟨S, hS, rfl⟩))

private lemma mem_of_matrix_lem_33 (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1) :
    matrixDef U V h ∈ aux_decl_407 g := by
  refine Subgroup.subset_closure (Or.inr (Or.inr ⟨U, isUnit_det_of_right_inverse h, ?_⟩))
  simp [matrixDef, inv_eq_right_inv h]

private lemma mem_of_matrix_lem_36 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    matrixDef_217 S hS ∈ aux_decl_407 g := by
  have aux_sym_5952 : SymplecticGroup.symJ (Fin g) ℤ ∈ aux_decl_407 g :=
    Subgroup.subset_closure (Or.inl rfl)
  have hneg : (-S)ᵀ = -S := by rw [transpose_neg, hS]
  have key : matrixDef_217 S hS = SymplecticGroup.symJ (Fin g) ℤ *
      matrixDef_106 (-S) hneg * (SymplecticGroup.symJ (Fin g) ℤ)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    simp [matrixDef_217, matrixDef_106, SymplecticGroup.coe_J, J, fromBlocks_multiply]
  rw [key]
  exact mul_mem (mul_mem aux_sym_5952 (mem_of_matrix_lem_45 _ _)) (inv_mem aux_sym_5952)

private lemma eq_of_matrix_lem_66 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (matrixDef_106 S hS).1 *ᵥ Sum.elim a c = Sum.elim (a + S *ᵥ c) c := by
  simp [matrixDef_106, fromBlocks_mulVec]

private lemma eq_of_matrix_lem_862 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (matrixDef_217 S hS).1 *ᵥ Sum.elim a c = Sum.elim a (S *ᵥ a + c) := by
  simp [matrixDef_217, fromBlocks_mulVec]

private lemma eq_of_matrix_lem_621 (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1)
    (a c : Fin g → ℤ) :
    (matrixDef U V h).1 *ᵥ Sum.elim a c = Sum.elim (U *ᵥ a) (Vᵀ *ᵥ c) := by
  simp [matrixDef, fromBlocks_mulVec]

private def AuxNs6428 (F : Finset (Fin g)) (γ : symplecticGroup (Fin g) ℤ) : Prop :=
  ∀ j ∉ F, γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0 ∧
    γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)

private lemma AuxNs6428.mul {F : Finset (Fin g)} {γ δ : symplecticGroup (Fin g) ℤ}
    (hγ : AuxNs6428 F γ) (hδ : AuxNs6428 F δ) : AuxNs6428 F (γ * δ) := by
  intro j hj
  simp only [MulMemClass.coe_mul, ← mulVec_mulVec, (hδ j hj).1, (hδ j hj).2, (hγ j hj).1,
    (hγ j hj).2, and_self]

private lemma aux_eq_lem_2866 (j : Fin g) :
    (Sum.elim (Pi.single j 1) 0 : Fin g ⊕ Fin g → ℤ) = Pi.single (Sum.inl j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

private lemma aux_lem_24397 (j : Fin g) :
    (Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) : Fin g ⊕ Fin g → ℤ) =
      Pi.single (Sum.inr j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

private lemma aux_eq_lem_14228 (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inr j) y = J (Fin g) ℤ y (Sum.inl j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inl j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← aux_eq_lem_2866, h] at h2
  rw [aux_eq_lem_2866, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

private lemma aux_eq_lem_892 (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inl j) y = -J (Fin g) ℤ y (Sum.inr j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inr j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← aux_lem_24397, h] at h2
  rw [aux_lem_24397, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

private def AuxNs294 (v : Fin g ⊕ Fin g → ℤ) : Prop :=
  ∀ d : ℤ, (∀ x, d ∣ v x) → IsUnit d

private lemma AuxNs294.aux_lem_300 {v : Fin g ⊕ Fin g → ℤ} (aux_sym_6589 : AuxNs294 v)
    (γ : symplecticGroup (Fin g) ℤ) : AuxNs294 (γ.1 *ᵥ v) := by
  intro d hd
  apply aux_sym_6589 d
  have hv' : v = (γ⁻¹).1 *ᵥ (γ.1 *ᵥ v) := by
    rw [mulVec_mulVec, ← MulMemClass.coe_mul, inv_mul_cancel]; simp
  intro x
  rw [hv']
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun y _ => Dvd.dvd.mul_left (hd y) _

private def auxDef_11348 (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  matrixDef_106 (single i i k) (by simp)

private def auxDef_10261 (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  matrixDef_217 (single i i k) (by simp)

private def auxDef_4570 (i j : Fin g) (k : ℤ) (hij : i ≠ j) : symplecticGroup (Fin g) ℤ :=
  matrixDef (1 + single i j k) (1 - single i j k) (by
    have h0 : single i j k * single i j k = 0 := by simp [Ne.symm hij]
    rw [add_mul, one_mul, mul_sub, mul_one, h0]; abel)

private lemma aux_mem_lem_1705 (i : Fin g) (k : ℤ) : auxDef_11348 i k ∈ aux_decl_407 g :=
  mem_of_matrix_lem_45 _ _

private lemma aux_mem_lem_1995 (i : Fin g) (k : ℤ) : auxDef_10261 i k ∈ aux_decl_407 g :=
  mem_of_matrix_lem_36 _ _

private lemma aux_mem_lem_380 (i j : Fin g) (k : ℤ) (hij : i ≠ j) :
    auxDef_4570 i j k hij ∈ aux_decl_407 g :=
  mem_of_matrix_lem_33 _ _ _

private lemma aux_eq_lem_4786 (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (auxDef_11348 i k).1 *ᵥ Sum.elim a c = Sum.elim (a + Pi.single i (k * c i)) c := by
  rw [auxDef_11348, eq_of_matrix_lem_66]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

private lemma aux_eq_lem_16098 (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (auxDef_10261 i k).1 *ᵥ Sum.elim a c = Sum.elim a (Pi.single i (k * a i) + c) := by
  rw [auxDef_10261, eq_of_matrix_lem_862]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

private lemma aux_lem_27205 (i j : Fin g) (k : ℤ) (hij : i ≠ j) (a c : Fin g → ℤ) :
    (auxDef_4570 i j k hij).1 *ᵥ Sum.elim a c =
      Sum.elim (a + Pi.single i (k * a j)) (c - Pi.single j (k * c i)) := by
  rw [auxDef_4570, eq_of_matrix_lem_621]
  congr 1 <;> funext x <;>
    simp [add_mulVec, sub_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]

private lemma of_finset_lem_124 {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    AuxNs6428 F (auxDef_11348 i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [aux_eq_lem_4786] <;> congr 1 <;> funext x <;> simp [Pi.single_apply, hij]

private lemma of_finset_lem_275 {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    AuxNs6428 F (auxDef_10261 i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [aux_eq_lem_16098] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hij]

private lemma of_finset_lem_89 {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) (hij : i ≠ j) : AuxNs6428 F (auxDef_4570 i j k hij) := by
  intro l hl
  have aux_sym_5033 : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [aux_lem_27205] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, aux_sym_5033, hjl]

private def aux_sym_257 (a c : Fin g → ℤ) : ℕ :=
  ∑ x, ((a x).natAbs + 2 * (c x).natAbs)

private lemma aux_lt_lem_338 {a c a' c' : Fin g → ℤ} (i : Fin g)
    (h : ∀ x, x ≠ i → a' x = a x ∧ c' x = c x)
    (hi : (a' i).natAbs + 2 * (c' i).natAbs < (a i).natAbs + 2 * (c i).natAbs) :
    aux_sym_257 a' c' < aux_sym_257 a c := by
  refine Finset.sum_lt_sum (fun x _ => ?_) ⟨i, Finset.mem_univ _, hi⟩
  by_cases hx : x = i
  · subst hx; exact hi.le
  · rw [(h x hx).1, (h x hx).2]

private lemma aux_lt_lem_82 (x y : ℤ) (hy : y ≠ 0) (h : y.natAbs ≤ x.natAbs) :
    ∃ k : ℤ, (x + k * y).natAbs < x.natAbs := by
  refine ⟨if (0 < x) = (0 < y) then -1 else 1, ?_⟩
  split_ifs with hs <;> simp at hs <;> omega

private lemma of_finset_lem_366 (F : Finset (Fin g)) : AuxNs6428 F 1 := by
  intro j _
  simp only [OneMemClass.coe_one, one_mulVec, and_self]

private lemma aux_sym_7831 (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) (n : ℕ) :
    ∀ a c : Fin g → ℤ, aux_sym_257 a c = n → (∀ j ∉ F, a j = 0 ∧ c j = 0) →
      AuxNs294 (Sum.elim a c) → ∃ h : symplecticGroup (Fin g) ℤ, h ∈ aux_decl_407 g ∧
        AuxNs6428 F h ∧ h.1 *ᵥ Sum.elim a c = Sum.elim (Pi.single p 1) 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a c hn hs hprim
  have step : ∀ (m : symplecticGroup (Fin g) ℤ) (a' c' : Fin g → ℤ), m ∈ aux_decl_407 g →
      AuxNs6428 F m → m.1 *ᵥ Sum.elim a c = Sum.elim a' c' → aux_sym_257 a' c' < aux_sym_257 a c →
      (∀ j ∉ F, a' j = 0 ∧ c' j = 0) →
        ∃ h : symplecticGroup (Fin g) ℤ, h ∈ aux_decl_407 g ∧
          AuxNs6428 F h ∧ h.1 *ᵥ Sum.elim a c = Sum.elim (Pi.single p 1) 0 := by
    intro m a' c' hm aux_sym_1617 h_step_27897 hw hs'
    obtain ⟨h, hh, h_step_8524, h_step_29782⟩ := ih _ (hn ▸ hw) a' c' rfl hs' (h_step_27897 ▸ hprim.aux_lem_300 m)
    exact ⟨h * m, mul_mem hh hm, h_step_8524.mul aux_sym_1617, by
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, h_step_27897, h_step_29782]⟩
  have aux_sym_9985 : ∀ i, (a i ≠ 0 ∨ c i ≠ 0) → i ∈ F := fun i hi => by
    by_contra h
    rcases hi with hi | hi
    · exact hi (hs i h).1
    · exact hi (hs i h).2
  have supp : ∀ (i : Fin g) (t : ℤ) (f : Fin g → ℤ), i ∈ F → (∀ j ∉ F, f j = 0) →
      ∀ j ∉ F, (f + Pi.single i t : Fin g → ℤ) j = 0 := by
    intro i t f hi hf j hj
    have : j ≠ i := fun h => hj (h ▸ hi)
    simp [hf j hj, this]
  have h_step_3632 : ∀ (i : Fin g) (t : ℤ) (f : Fin g → ℤ), i ∈ F → (∀ j ∉ F, f j = 0) →
      ∀ j ∉ F, (Pi.single i t + f : Fin g → ℤ) j = 0 := by
    intro i t f hi hf j hj
    rw [add_comm]; exact supp i t f hi hf j hj
  by_cases hA : ∃ i, a i ≠ 0 ∧ c i ≠ 0
  · obtain ⟨i, hai, hci⟩ := hA
    have h_step_54402 := aux_sym_9985 i (Or.inl hai)
    rcases le_or_gt (c i).natAbs (a i).natAbs with hle | hlt
    · obtain ⟨k, hk⟩ := aux_lt_lem_82 (a i) (c i) hci hle
      exact step (auxDef_11348 i k) _ _ (aux_mem_lem_1705 i k) (of_finset_lem_124 h_step_54402 k)
        (aux_eq_lem_4786 i k a c) (aux_lt_lem_338 i (fun x hx => by simp [hx]) (by simp; omega))
        (fun j hj => ⟨supp i _ a h_step_54402 (fun j hj => (hs j hj).1) j hj, (hs j hj).2⟩)
    · obtain ⟨k, hk⟩ := aux_lt_lem_82 (c i) (a i) hai hlt.le
      exact step (auxDef_10261 i k) _ _ (aux_mem_lem_1995 i k) (of_finset_lem_275 h_step_54402 k)
        (aux_eq_lem_16098 i k a c) (aux_lt_lem_338 i (fun x hx => by simp [hx]) (by simp; omega))
        (fun j hj => ⟨(hs j hj).1, h_step_3632 i _ c h_step_54402 (fun j hj => (hs j hj).2) j hj⟩)
  push Not at hA
  by_cases hB : ∃ i, c i ≠ 0
  · obtain ⟨i, hci⟩ := hB
    have hai : a i = 0 := by
      by_contra h; exact hci (hA i h)
    have h_step_54402 := aux_sym_9985 i (Or.inr hci)
    refine step (auxDef_10261 i (-1) * auxDef_11348 i 1) (a + Pi.single i (c i))
      (Pi.single i (-(c i)) + c) (mul_mem (aux_mem_lem_1995 i _) (aux_mem_lem_1705 i _))
      ((of_finset_lem_275 h_step_54402 _).mul (of_finset_lem_124 h_step_54402 _)) ?_
      (aux_lt_lem_338 i (fun x hx => by simp [hx]) (by simp [hai]; omega))
      (fun j hj => ⟨supp i _ a h_step_54402 (fun j hj => (hs j hj).1) j hj,
        h_step_3632 i _ c h_step_54402 (fun j hj => (hs j hj).2) j hj⟩)
    rw [MulMemClass.coe_mul, ← mulVec_mulVec, aux_eq_lem_4786, aux_eq_lem_16098]
    simp [hai]
  push Not at hB
  have hc : c = 0 := funext hB
  subst hc
  by_cases hC : ∃ i j, i ≠ j ∧ a i ≠ 0 ∧ a j ≠ 0
  · have key : ∀ i j (hij : i ≠ j), a i ≠ 0 → a j ≠ 0 →
        (a j).natAbs ≤ (a i).natAbs →
        ∃ h : symplecticGroup (Fin g) ℤ, h ∈ aux_decl_407 g ∧ AuxNs6428 F h ∧
          h.1 *ᵥ Sum.elim a 0 = Sum.elim (Pi.single p 1) 0 := by
      intro i j hij hai haj hle
      obtain ⟨k, hk⟩ := aux_lt_lem_82 (a i) (a j) haj hle
      have h_step_54402 := aux_sym_9985 i (Or.inl hai)
      have h_step_6866 := aux_sym_9985 j (Or.inl haj)
      refine step (auxDef_4570 i j k hij) (a + Pi.single i (k * a j)) 0
        (aux_mem_lem_380 i j k hij) (of_finset_lem_89 h_step_54402 h_step_6866 k hij) ?_
        (aux_lt_lem_338 i (fun x hx => by simp [hx]) (by simp; omega))
        (fun l hl => ⟨supp i _ a h_step_54402 (fun j hj => (hs j hj).1) l hl, rfl⟩)
      rw [aux_lem_27205]; simp
    obtain ⟨i, j, hij, hai, haj⟩ := hC
    rcases le_total (a j).natAbs (a i).natAbs with hle | hle
    · exact key i j hij hai haj hle
    · exact key j i hij.symm haj hai hle
  push Not at hC
  obtain ⟨q, hq⟩ : ∃ q, a q ≠ 0 := by
    by_contra h
    push Not at h
    have h2 := hprim 2 (fun x => by cases x <;> simp [h])
    rw [Int.isUnit_iff] at h2
    omega
  have h_step_37999 := aux_sym_9985 q (Or.inl hq)
  obtain ⟨u, ha⟩ : ∃ u, a = Pi.single q u := ⟨a q, funext fun x => by
    by_cases hx : x = q
    · subst hx; simp
    · simp [hx, hC q x (Ne.symm hx) hq]⟩
  subst ha
  have hu : IsUnit u := hprim u (fun x => by
    cases x with
    | inl x => by_cases hx : x = q <;> simp [hx]
    | inr x => simp)
  rcases Int.isUnit_iff.1 hu with rfl | rfl
  · by_cases hqp : q = p
    · subst hqp
      exact ⟨1, one_mem _, of_finset_lem_366 F, by rw [OneMemClass.coe_one, one_mulVec]⟩
    · refine ⟨auxDef_4570 q p (-1) hqp * auxDef_4570 p q 1 (Ne.symm hqp),
        mul_mem (aux_mem_lem_380 _ _ _ _) (aux_mem_lem_380 _ _ _ _),
        (of_finset_lem_89 h_step_37999 hp _ _).mul (of_finset_lem_89 hp h_step_37999 _ _), ?_⟩
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, aux_lem_27205, aux_lem_27205]
      congr 1 <;> funext x <;> simp [Pi.single_apply, Ne.symm hqp] <;> split_ifs <;> omega
  · by_cases hqp : q = p
    · subst hqp
      refine ⟨auxDef_10261 q 1 * auxDef_11348 q (-2) * auxDef_10261 q 1,
        mul_mem (mul_mem (aux_mem_lem_1995 _ _) (aux_mem_lem_1705 _ _)) (aux_mem_lem_1995 _ _),
        ((of_finset_lem_275 hp _).mul (of_finset_lem_124 hp _)).mul (of_finset_lem_275 hp _), ?_⟩
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec,
        aux_eq_lem_16098, aux_eq_lem_4786, aux_eq_lem_16098]
      congr 1 <;> funext x <;> simp [Pi.single_apply] <;> split_ifs <;> omega
    · refine ⟨auxDef_4570 q p 1 hqp * auxDef_4570 p q (-1) (Ne.symm hqp),
        mul_mem (aux_mem_lem_380 _ _ _ _) (aux_mem_lem_380 _ _ _ _),
        (of_finset_lem_89 h_step_37999 hp _ _).mul (of_finset_lem_89 hp h_step_37999 _ _), ?_⟩
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, aux_lem_27205, aux_lem_27205]
      congr 1 <;> funext x <;> simp [Pi.single_apply, Ne.symm hqp] <;> split_ifs <;> omega

private lemma eq_of_finset_lem_189 (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) (a c : Fin g → ℤ)
    (hs : ∀ j ∉ F, a j = 0 ∧ c j = 0) (hcp : c p = 1) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ aux_decl_407 g ∧ AuxNs6428 F h ∧
      h.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      h.1 *ᵥ Sum.elim a c = Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set e : Fin g → ℤ := Pi.single p 1 with he
  set S : Matrix (Fin g) (Fin g) ℤ := single p p (a ⬝ᵥ c) - (vecMulVec a e + vecMulVec e a)
    with h_step_38171
  have hS : Sᵀ = S := by
    rw [h_step_38171, transpose_sub, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
      transpose_single, add_comm (vecMulVec e a)]
  set d : Fin g → ℤ := c - e with h_step_14440
  have hd : d p = 0 := by simp [h_step_14440, he, hcp]
  have h_step_12493 : vecMulVec e d * vecMulVec e d = 0 := by
    ext x y
    simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single p (fun z _ hz => by simp [he, hz]) (by simp)]
    simp [hd]
  have hUV : (1 + vecMulVec e d) * (1 - vecMulVec e d) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, h_step_12493]; abel
  have hSc : a + S *ᵥ c = 0 := by
    funext x
    simp [h_step_38171, sub_mulVec, add_mulVec, vecMulVec_mulVec, single_mulVec, he, hcp,
      Pi.single_apply, Function.update_apply]
  refine ⟨matrixDef _ _ hUV * matrixDef_106 S hS,
    mul_mem (mem_of_matrix_lem_33 _ _ _) (mem_of_matrix_lem_45 _ _), ?_, ?_, ?_⟩
  · intro j hj
    have h_step_3961 : p ≠ j := fun h => hj (h ▸ hp)
    have hdj : d j = 0 := by simp [h_step_14440, he, (hs j hj).2, Ne.symm h_step_3961]
    have h_step_18784 : S *ᵥ Pi.single j 1 = 0 := by
      funext x
      simp [h_step_38171, he, h_step_3961, Ne.symm h_step_3961, (hs j hj).1, Pi.single_apply, vecMulVec_apply]
    constructor
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, eq_of_matrix_lem_66, eq_of_matrix_lem_621]
      congr 1 <;> funext x <;>
        simp [he, hdj, Pi.single_apply, vecMulVec_apply, one_apply]
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, eq_of_matrix_lem_66, h_step_18784,
        eq_of_matrix_lem_621]
      congr 1 <;> funext x <;>
        simp [he, Ne.symm h_step_3961, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, eq_of_matrix_lem_66, eq_of_matrix_lem_621]
    congr 1 <;> funext x <;>
      simp [he, hd, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, eq_of_matrix_lem_66, hSc, eq_of_matrix_lem_621]
    congr 1 <;> funext x <;>
      simp [sub_mulVec, vecMulVec_mulVec, he, h_step_14440, hcp, Pi.single_apply]

private lemma aux_eq_lem_5842 (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) : (γ.1 *ᵥ Sum.elim (Pi.single p 1) 0) x = γ.1 x (Sum.inl p) := by
  rw [aux_eq_lem_2866, mulVec_single_one]; rfl

private lemma aux_eq_lem_2699 (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) :
    (γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1)) x = γ.1 x (Sum.inr p) := by
  rw [aux_lem_24397, mulVec_single_one]; rfl

private lemma eq_of_finset_lem_69 (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F)
    (γ : symplecticGroup (Fin g) ℤ) (hγ : AuxNs6428 F γ) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ aux_decl_407 g ∧ AuxNs6428 F h ∧
      (h * γ).1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      (h * γ).1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) =
        Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set v := γ.1 *ᵥ Sum.elim (Pi.single p 1) 0 with aux_sym_6589
  have aux_sym_4750 : ∀ j ∉ F, (v ∘ Sum.inl) j = 0 ∧ (v ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, aux_sym_6589, aux_eq_lem_5842,
      aux_eq_lem_14228 γ j (hγ j hj).1, aux_eq_lem_892 γ j (hγ j hj).2]
    simp [J, one_apply, hpj]
  have hprim : AuxNs294 (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)) := by
    rw [Sum.elim_comp_inl_inr, aux_sym_6589]
    refine AuxNs294.aux_lem_300 (fun d hd => isUnit_of_dvd_one ?_) γ
    simpa using hd (Sum.inl p)
  obtain ⟨h₁, hh₁, hF₁, hv₁⟩ := aux_sym_7831 F p hp _ _ _ rfl aux_sym_4750 hprim
  rw [Sum.elim_comp_inl_inr] at hv₁
  set δ := h₁ * γ with hδ
  have hδ₁ : δ.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 := by
    rw [hδ, MulMemClass.coe_mul, ← mulVec_mulVec, ← aux_sym_6589, hv₁]
  have h_step_44505 : AuxNs6428 F δ := hF₁.mul hγ
  set w := δ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) with hw
  have h_step_12413 : ∀ j ∉ F, (w ∘ Sum.inl) j = 0 ∧ (w ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, hw, aux_eq_lem_2699,
      aux_eq_lem_14228 δ j (h_step_44505 j hj).1, aux_eq_lem_892 δ j (h_step_44505 j hj).2]
    simp [J, one_apply, hpj]
  have hwp : (w ∘ Sum.inr) p = 1 := by
    simp only [Function.comp_apply, hw, aux_eq_lem_2699, aux_eq_lem_14228 δ p hδ₁]
    simp [J]
  obtain ⟨h₂, hh₂, hF₂, he₂, hf₂⟩ := eq_of_finset_lem_189 F p hp _ _ h_step_12413 hwp
  rw [Sum.elim_comp_inl_inr] at hf₂
  refine ⟨h₂ * h₁, mul_mem hh₂ hh₁, hF₂.mul hF₁, ?_, ?_⟩
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, hδ₁, he₂]
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, ← hw, hf₂]

private lemma mem_of_finset_lem_6 (F : Finset (Fin g)) :
    ∀ γ : symplecticGroup (Fin g) ℤ, AuxNs6428 F γ → γ ∈ aux_decl_407 g := by
  induction F using Finset.induction_on with
  | empty =>
    intro γ hγ
    have h_step_33313 : γ = 1 := by
      apply Subtype.ext
      ext x y
      rw [OneMemClass.coe_one]
      cases y with
      | inl j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).1 x
        rw [aux_eq_lem_5842, aux_eq_lem_2866] at this
        rw [this]; simp [one_apply, Pi.single_apply]
      | inr j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).2 x
        rw [aux_eq_lem_2699, aux_lem_24397] at this
        rw [this]; simp [one_apply, Pi.single_apply]
    rw [h_step_33313]; exact one_mem _
  | insert p F hp ih =>
    intro γ hγ
    obtain ⟨h, hh, h_step_8524, h₁, h₂⟩ :=
      eq_of_finset_lem_69 _ p (Finset.mem_insert_self p F) γ hγ
    have hF : AuxNs6428 F (h * γ) := by
      intro j hj
      by_cases h_step_3961 : j = p
      · subst h_step_3961; exact ⟨h₁, h₂⟩
      · exact (h_step_8524.mul hγ) j (by simp [h_step_3961, hj])
    have hγ' : γ = h⁻¹ * (h * γ) := by group
    rw [hγ']
    exact mul_mem (inv_mem hh) (ih _ hF)

theorem aux_lem_3592 : matrixDetSubgroupDef := by
  intro g
  rw [eq_top_iff]
  intro γ _
  exact mem_of_finset_lem_6 Finset.univ γ fun j hj => absurd (Finset.mem_univ j) hj

end aux_sym_5167.aux_sym_6953
