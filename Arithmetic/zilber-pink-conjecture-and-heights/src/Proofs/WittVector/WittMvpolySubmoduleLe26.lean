module
public import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem14

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

theorem aux_le_lem_5504 (l : Fin 7) : auxDef_13604 (m + 1) l ≤ m + 1 := by unfold auxDef_13604; split_ifs <;> omega

theorem aux_lt_lem_163 (l : Fin 7) : 0 < auxDef_13604 (m + 1) l := by unfold auxDef_13604; split_ifs <;> omega

def aux_decl_390 (m : ℕ) (l : Fin 7) : aux_sym_384 (auxDef_13604 (m + 1)) := ⟨(l, 0), aux_lt_lem_163 l⟩

omit [Fact p.Prime] in
theorem coeff_lem_32 (l : Fin 7) : (aux_sym_3790 p (auxDef_13604 (m + 1)) K l).coeff 0 = X (aux_decl_390 m l) := by
  simp [aux_sym_3790, aux_decl_390, aux_lt_lem_163 l]

omit [Fact p.Prime] in
theorem aux_eq_lem_15640 (i : Fin 2) : aux_sym_240 p K m (aux_sym_2528 p _ K (X i)) = X (aux_decl_390 m (i.castLE (by norm_num))) ^ p ^ m := by
  have hb : aux_sym_2528 p (auxDef_2553 2 (m + 1)) K (X i) = X ⟨(i, 0), Nat.succ_pos m⟩ ^ p ^ m := by
    simp [aux_sym_2528, aux_sym_3790]
  rw [hb, map_pow]
  congr 1
  rw [aux_sym_240, ev]
  refine (MvPolynomial.aeval_X _ _).trans ?_
  fin_cases i <;> exact coeff_lem_32 _

theorem aux_eq_lem_12312 (z : Fin 7 → ℤ) (l : Fin 7) :
    aux_sym_79 _ K (wittDef_21 p K z) (X (aux_decl_390 m l)) = (z l : AuxStruct4 K (auxDef_13604 (m + 1))) + X (aux_decl_390 m l) := by
  rw [aux_sym_79, ev]
  refine (MvPolynomial.aeval_X _ _).trans ?_
  show ((aux_sym_3628.map (C : K →+* AuxStruct4 K (auxDef_13604 (m + 1))) (wittDef_21 p K z) + aux_sym_3790 p (auxDef_13604 (m + 1)) K) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, coeff_lem_32]
  congr 1
  show C (WittVector.constantCoeff (z l : WittVector p K)) = _
  rw [map_intCast, map_intCast]

theorem aux_eq_lem_14417 [CharP K p] (z : Fin 7 → ℤ) (l : Fin 7) :
    aux_sym_79 _ K (wittDef_21 p K z) (X (aux_decl_390 m l) ^ p ^ m) = (z l : AuxStruct4 K (auxDef_13604 (m + 1))) + X (aux_decl_390 m l) ^ p ^ m := by
  rw [map_pow, aux_eq_lem_12312, add_pow_char_pow]
  congr 1
  have h := congrArg (ZMod.castHom (dvd_refl p) (AuxStruct4 K (auxDef_13604 (m + 1))))
    (ZMod.pow_card_pow (p := p) (n := m) (z l : ZMod p))
  simpa only [map_pow, map_intCast] using h

private theorem aux_mem_lem_1106 {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (v : aux_sym_384 dep) (k : ℕ) :
    (X v ^ k : AuxStruct4 K dep) ∈ submoduleDef_85 p dep K ω (k * (ω v.1.1 * aux_sym_3308 p v)) := by
  rw [X_pow_eq_monomial, aux_iff_lem_956]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [aux_sym_377, Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem aux_mem_lem_2376 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ θ : ℝ} {Q : AuxStruct4 K dep}
    (h : Q ∈ submoduleDef_85 p dep K ω γ) (ht : θ < γ) : Q ∈ submoduleDef_80 p dep K ω θ :=
  aux_iff_lem_549.2 fun a ha => by rw [aux_iff_lem_956.1 h a ha]; exact ht

private theorem aux_mem_lem_718 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ δ : ℝ} {Q : AuxStruct4 K dep}
    (h : Q ∈ submoduleDef_85 p dep K ω γ) (hγ : γ ≤ δ) : Q ∈ submoduleDef_45 p dep K ω δ :=
  aux_sym_6919.2 fun a ha => (aux_iff_lem_956.1 h a ha).le.trans hγ

private theorem aeval_mem_of_mvpoly_sum_lem {σ ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} (g : σ → AuxStruct4 K dep) (w : σ → ℝ)
    (hg : ∀ s, g s ∈ submoduleDef_45 p dep K ω (w s)) {P : MvPolynomial σ K} {γ : ℝ}
    (hP : ∀ a ∈ P.support, (a.sum fun s c => (c : ℝ) * w s) ≤ γ) : aeval g P ∈ submoduleDef_45 p dep K ω γ := by
  classical
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ (aux_sym_6919.2 fun b hb => (aux_sym_6919.1 ?_ b hb).trans (hP a ha))
  simp only [Finsupp.prod, Finsupp.sum]
  induction a.support using Finset.induction_on with
  | empty => simpa using aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p dep K ω 0)) 0
  | insert s t hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs]
    exact aux_sym_3570 (aux_mem_lem_1507 (hg s) _) ih

private theorem aux_mem_lem_46 (ω : Fin 7 → ℝ) {l : Fin 7} (hl : l ≠ 6) :
    (X (aux_decl_390 m l) ^ p ^ m : AuxStruct4 K (auxDef_13604 (m + 1))) ∈ submoduleDef_85 p _ K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := aux_mem_lem_1106 (p := p) (K := K) ω (aux_decl_390 m l) (p ^ m)
  have key : ((p ^ m : ℕ) : ℝ) * (ω (aux_decl_390 m l).1.1 * aux_sym_3308 p (aux_decl_390 m l)) = ω l := by
    simp only [aux_decl_390, aux_sym_3308, auxDef_13604, hl, ↓reduceIte, zero_add, Nat.cast_pow]
    field_simp
    ring
  rwa [key] at h

theorem aux_mem_lem_1366 {l : Fin 7} (hl : l ≠ 6) : (X (aux_decl_390 m l) ^ p ^ m : AuxStruct4 K (auxDef_13604 (m + 1))) ∈ submoduleDef_85 p _ K 1 1 :=
  aux_mem_lem_46 1 hl

theorem mem_of_mvpoly_lem_24 {f : MvPolynomial (Fin 2) K} {δ : ℕ} (hf : f.IsHomogeneous δ) {ω : Fin 7 → ℝ} {τ : ℝ}
    (h0 : ω 0 ≤ τ) (h1 : ω 1 ≤ τ) : aux_sym_240 p K m (aux_sym_2528 p _ K f) ∈ submoduleDef_45 p _ K ω (τ * δ) := by
  have e := congrArg (· f) (aeval_unique ((aux_sym_240 p K m).comp (aux_sym_2528 p (auxDef_2553 2 (m + 1)) K)))
  simp only [AlgHom.comp_apply] at e
  rw [e]
  refine aeval_mem_of_mvpoly_sum_lem _ (fun _ => τ) (fun i => ?_) fun a ha => ?_
  · show aux_sym_240 p K m (aux_sym_2528 p _ K (X i)) ∈ _
    rw [aux_eq_lem_15640]
    have hl : i.castLE (by norm_num : 2 ≤ 7) ≠ 6 := by fin_cases i <;> decide
    refine aux_mem_lem_718 (aux_mem_lem_46 ω hl) ?_
    fin_cases i
    · exact h0
    · exact h1
  · have hd := hf (mem_support_iff.1 ha)
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hd
    rw [← hd, Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem aux_mem_lem_1919 {γ : ℝ} {P : AuxStruct4 K (auxDef_2553 2 (m + 1))} (h : P ∈ submoduleDef_45 p _ K 1 γ) : aux_sym_240 p K m P ∈ submoduleDef_45 p _ K 1 γ := by
  rw [aux_sym_240, ev]
  refine aeval_mem_of_mvpoly_sum_lem _ (fun v => aux_sym_3308 p v) (fun v => ?_) fun a ha => ?_
  · obtain ⟨⟨i, j⟩, hj⟩ := v
    have hd : auxDef_13604 (m + 1) (i.castLE (by norm_num : 2 ≤ 7)) = m + 1 := by fin_cases i <;> rfl
    have hj' : j < auxDef_13604 (m + 1) (i.castLE (by norm_num : 2 ≤ 7)) := by rw [hd]; exact hj
    have hu : ![aux_sym_3790 p (auxDef_13604 (m + 1)) K 0, aux_sym_3790 p (auxDef_13604 (m + 1)) K 1] i =
        aux_sym_3790 p (auxDef_13604 (m + 1)) K (i.castLE (by norm_num)) := by fin_cases i <;> rfl
    have h := aux_mem_lem_1106 (p := p) (K := K) (1 : Fin 7 → ℝ) ⟨(i.castLE (by norm_num : 2 ≤ 7), j), hj'⟩ 1
    rw [pow_one, Nat.cast_one, Pi.one_apply, one_mul, one_mul] at h
    refine aux_mem_lem_718 (γ := aux_sym_3308 p (⟨(i.castLE (by norm_num : 2 ≤ 7), j), hj'⟩ : aux_sym_384 (auxDef_13604 (m + 1)))) ?_ (le_of_eq ?_)
    · show (![aux_sym_3790 p (auxDef_13604 (m + 1)) K 0, aux_sym_3790 p (auxDef_13604 (m + 1)) K 1] i).coeff j ∈ _
      rw [hu]
      simpa only [aux_sym_3790, WittVector.coeff_mk, hj', ↓reduceDIte] using h
    · simp only [aux_sym_3308, hd, auxDef_2553]
  · simpa [aux_sym_377, Finsupp.weight_apply] using aux_sym_6919.1 h a ha

theorem aux_mem_lem_2329 {ω : Fin 7 → ℝ} (h : ω 6 = 1) : (X (aux_decl_390 m 6) : AuxStruct4 K (auxDef_13604 (m + 1))) ∈ submoduleDef_85 p _ K ω 1 := by
  have hx := aux_mem_lem_1106 (p := p) (K := K) ω (aux_decl_390 m 6) 1
  have key : ((1 : ℕ) : ℝ) * (ω (aux_decl_390 m 6).1.1 * aux_sym_3308 p (aux_decl_390 m 6)) = 1 := by
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    simp only [aux_decl_390, aux_sym_3308, auxDef_13604, ↓reduceIte, h, zero_add, pow_one, Nat.cast_one, one_mul]
    exact div_self hp
  rwa [key, pow_one] at hx

variable (p K m) in
def aux_sym_7793 (v : Fin 3) : AuxStruct4 K (auxDef_13604 (m + 1)) := aux_sym_240 p K m (aux_sym_2528 p _ K (![X 0, X 1, X 0 + X 1] v)) - X (aux_decl_390 m 6)

theorem aux_mem_lem_461 (v : Fin 3) : aux_sym_7793 p K m v ∈ submoduleDef_85 p _ K 1 1 := by
  have aux_sym_10106 : (X (aux_decl_390 m 6) : AuxStruct4 K (auxDef_13604 (m + 1))) ∈ submoduleDef_85 p _ K 1 1 := aux_mem_lem_2329 rfl
  have hx : ∀ i : Fin 2, aux_sym_240 p K m (aux_sym_2528 p _ K (X i)) ∈ submoduleDef_85 p _ K 1 1 := fun i => by
    rw [aux_eq_lem_15640]
    exact aux_mem_lem_1366 (by fin_cases i <;> decide)
  fin_cases v
  · exact Submodule.sub_mem _ (hx 0) aux_sym_10106
  · exact Submodule.sub_mem _ (hx 1) aux_sym_10106
  · refine Submodule.sub_mem _ ?_ aux_sym_10106
    show aux_sym_240 p K m (aux_sym_2528 p _ K (X 0 + X 1)) ∈ _
    rw [map_add, map_add]
    exact Submodule.add_mem _ (hx 0) (hx 1)

theorem aux_eq_lem_3430 [CharP K p] (v : Fin 3) (z : Fin 2 → ℤ) :
    aux_sym_79 _ K (wittDef_21 p K (auxDef_9556 v z)) (aux_sym_7793 p K m v) = aux_sym_7793 p K m v := by
  have hx : ∀ i : Fin 2, aux_sym_79 _ K (wittDef_21 p K (auxDef_9556 v z)) (aux_sym_240 p K m (aux_sym_2528 p _ K (X i))) =
      ((z i : ℤ) : AuxStruct4 K (auxDef_13604 (m + 1))) + aux_sym_240 p K m (aux_sym_2528 p _ K (X i)) := fun i => by
    rw [aux_eq_lem_15640, aux_eq_lem_14417]
    congr 2
    fin_cases i <;> fin_cases v <;> rfl
  have aux_sym_10106 : aux_sym_79 _ K (wittDef_21 p K (auxDef_9556 v z)) (X (aux_decl_390 m 6)) =
      ((![z 0, z 1, z 0 + z 1] v : ℤ) : AuxStruct4 K (auxDef_13604 (m + 1))) + X (aux_decl_390 m 6) := aux_eq_lem_12312 _ 6
  unfold aux_sym_7793
  rw [map_sub, aux_sym_10106]
  fin_cases v <;> simp at hx ⊢
  all_goals simp [hx]
  all_goals ring

theorem aux_mem_lem_2325 [CharP K p] (v : Fin 3) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    aux_sym_7793 p K m v ^ i ∈ submoduleFinsetIInfDef p K m v θ := by
  have h1 : (aux_sym_5845 (Finset.univ : Finset (Fin 7)) : Fin 7 → ℝ) = 1 := funext fun l => by simp [aux_sym_5845]
  rw [submoduleFinsetIInfDef]
  refine (Submodule.mem_iInf _).2 fun z => ?_
  show aux_sym_79 _ K (wittDef_21 p K (auxDef_9556 v z)) (aux_sym_7793 p K m v ^ i) ∈ submoduleDef_80 p _ K (aux_sym_5845 Finset.univ) θ
  rw [map_pow, aux_eq_lem_3430, h1]
  exact aux_mem_lem_2376 (by simpa using aux_mem_lem_1686 (aux_mem_lem_461 (p := p) (K := K) (m := m) v) i) hi

theorem aux_mem_lem_383 {v : Fin 3} {θ : ℝ} {Q : AuxStruct4 K (auxDef_13604 (m + 1))} (h : Q ∈ submoduleFinsetIInfDef p K m v θ)
    (R : AuxStruct4 K (auxDef_13604 (m + 1))) : Q * R ∈ submoduleFinsetIInfDef p K m v θ := by
  rw [submoduleFinsetIInfDef] at h ⊢
  exact (Submodule.mem_iInf _).2 fun z =>
    aux_mem_lem_796 (aux_le_lem_303 _) ((Submodule.mem_iInf _).1 h z) R

theorem aux_mem_lem_1000 [CharP K p] (v : Fin 3) {G : ℕ} {θ g σ N : ℝ} (hg : g + θ < G) (hN : G + σ ≤ N)
    {W : AuxStruct4 K (auxDef_13604 (m + 1))} (hW : W ∈ submoduleDef_41 p _ K 1 σ) :
    aux_sym_240 p K m (aux_sym_2528 p _ K (![X 0, X 1, X 0 + X 1] v)) ^ G * W ∈
      (submoduleFinsetIInfDef p K m v θ ⊓ aux_sym_8139 p _ K N) ⊔ (submoduleDef_80 p _ K (aux_sym_5845 {6}) g ⊓ aux_sym_8139 p _ K N) := by
  have hL : aux_sym_240 p K m (aux_sym_2528 p _ K (![X 0, X 1, X 0 + X 1] v)) = aux_sym_7793 p K m v + X (aux_decl_390 m 6) := by
    rw [aux_sym_7793, sub_add_cancel]
  have aux_sym_10106 : (X (aux_decl_390 m 6) : AuxStruct4 K (auxDef_13604 (m + 1))) ∈ submoduleDef_85 p _ K 1 1 := aux_mem_lem_2329 rfl
  have h_step_25839 : (X (aux_decl_390 m 6) : AuxStruct4 K (auxDef_13604 (m + 1))) ∈ submoduleDef_85 p _ K (aux_sym_5845 {6}) 1 := aux_mem_lem_2329 (by simp [aux_sym_5845])
  rw [hL, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  have h_step_17209 : i ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [show aux_sym_7793 p K m v ^ i * X (aux_decl_390 m 6) ^ (G - i) * (G.choose i : AuxStruct4 K (auxDef_13604 (m + 1))) * W =
    G.choose i • (aux_sym_7793 p K m v ^ i * (X (aux_decl_390 m 6) ^ (G - i) * W)) by rw [nsmul_eq_mul]; ring]
  refine nsmul_mem ?_ _
  have hT : aux_sym_7793 p K m v ^ i * (X (aux_decl_390 m 6) ^ (G - i) * W) ∈ aux_sym_8139 p _ K N := by
    have h1 := aux_mem_lem_2493 (aux_mem_lem_718 (aux_mem_lem_1686 (aux_mem_lem_461 (p := p) (K := K) (m := m) v) i) le_rfl)
      (aux_mem_lem_2493 (aux_mem_lem_718 (aux_mem_lem_1686 aux_sym_10106 (G - i)) le_rfl) hW)
    refine aux_iff_lem_1151.2 fun a ha => (aux_iff_lem_1151.1 h1 a ha).trans_le ?_
    rw [Nat.cast_sub h_step_17209]
    linarith
  by_cases hθ : θ < i
  · exact Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨aux_mem_lem_383 (aux_mem_lem_2325 v hθ) _, hT⟩)
  ·
    replace hθ := not_lt.1 hθ
    refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨?_, hT⟩)
    rw [mul_left_comm]
    have hg' : g < ((G - i : ℕ) : ℝ) * 1 := by
      rw [Nat.cast_sub h_step_17209]
      linarith
    have hR : aux_sym_7793 p K m v ^ i * W ∈ submoduleDef_52 p _ K (aux_sym_5845 {6}) 0 :=
      aux_iff_lem_1923.2 fun a _ => aux_le_lem_931 (aux_le_lem_303 _) a
    have h := aux_mem_lem_1528 (aux_mem_lem_2376 (aux_mem_lem_1686 h_step_25839 (G - i)) hg') hR
    rwa [add_zero] at h

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845
