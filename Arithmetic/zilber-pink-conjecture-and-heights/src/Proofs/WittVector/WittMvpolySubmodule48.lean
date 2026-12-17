import Proofs.MvPolynomial.MvpolySubmodulePrimeLe7
import Proofs.MvPolynomial.MvpolySubmodulePrime3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open AuxNs4199

namespace aux_sym_9762
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}

def aux_sym_1010 (l : L) (h : 0 < dep l) : aux_sym_384 dep := ⟨(l, 0), h⟩

theorem coeff_lem_32 (l : L) (h : 0 < dep l) : (aux_sym_3790 p dep K l).coeff 0 = X (aux_sym_1010 l h) := by
  simp only [aux_sym_3790, WittVector.coeff_mk]
  exact dif_pos h

theorem aux_eq_lem_2524 (y : L → ℤ) (l : L) (h : 0 < dep l) :
    aux_sym_79 dep K (wittDef_21 p K y) (X (aux_sym_1010 l h)) = (y l : AuxStruct4 K dep) + X (aux_sym_1010 l h) := by
  rw [aux_sym_79, aux_sym_3628.eq_of_ring_hom_lem_69, aux_lem_23598]
  show ((wittDef_21 p (AuxStruct4 K dep) y + aux_sym_3790 p dep K) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, coeff_eq_lem_134, coeff_lem_32 l h]

theorem eval_mem_of_mvpoly_ring_hom_lem_5 {ι : Type} (hω : ∀ l, 0 ≤ ω l) (ψ : MvPolynomial ι ℤ →+* AuxStruct4 K dep) (g : ι → ℤ)
    (h : ∀ l, ψ (X l) - (g l : AuxStruct4 K dep) ∈ submoduleDef_52 p dep K ω 1) (F : MvPolynomial ι ℤ) :
    ψ F - ((eval g F : ℤ) : AuxStruct4 K dep) ∈ submoduleDef_52 p dep K ω 1 := by
  have mul : ∀ {Q : AuxStruct4 K dep} (R : AuxStruct4 K dep), Q ∈ submoduleDef_52 p dep K ω 1 → Q * R ∈ submoduleDef_52 p dep K ω 1 := fun R hQ => by
    simpa using aux_mem_lem_766 hQ (aux_iff_lem_1923.2 fun a _ => aux_le_lem_931 hω a : R ∈ submoduleDef_52 p dep K ω 0)
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG =>
    rw [map_add, map_add, Int.cast_add, add_sub_add_comm]
    exact Submodule.add_mem _ hF hG
  | mul_X F l hF =>
    have e : ψ (F * X l) - ((eval g (F * X l) : ℤ) : AuxStruct4 K dep) =
        (ψ F - ((eval g F : ℤ) : AuxStruct4 K dep)) * ψ (X l) + (ψ (X l) - (g l : AuxStruct4 K dep)) * ((eval g F : ℤ) : AuxStruct4 K dep) := by
      rw [map_mul, map_mul, eval_X, Int.cast_mul]
      ring
    rw [e]
    exact Submodule.add_mem _ (mul _ hF) (mul _ (h l))

theorem aux_mem_lem_1106 {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1) (j : ℕ) :
    ((X (aux_sym_1010 l h) ^ p ^ m) ^ j : AuxStruct4 K dep) ∈ submoduleDef_85 p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 := AuxNs2270.aux_mem_lem_684 (p := p) (K := K) (ω := ω) (aux_sym_1010 l h) (p ^ m)
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * aux_sym_3308 p (aux_sym_1010 l h)) = ω l := by
    show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact aux_mem_lem_1686 (e ▸ h1) j

theorem aux_mem_lem_760 [Fintype L] [DecidableEq L] (hω : ∀ l, 0 ≤ ω l) {y : aux_sym_3628 p L K} {Q : AuxStruct4 K dep} (h : aux_sym_79 dep K y Q ∈ submoduleDef_52 p dep K ω 1) {a : ℕ}
    {θ : ℝ} (hθ : θ < a) (R R' : AuxStruct4 K dep) : R * Q ^ a * R' ∈ submoduleComapDef dep K y ω θ := by
  rw [mul_comm R, mul_assoc]
  refine aux_mem_lem_796 hω ?_ _
  rw [submoduleComapDef, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact AuxNs2270.aux_mem_lem_2193 (aux_mem_lem_123 h a) (by rwa [mul_one])

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ}

theorem mvpoly_eval_mem_of_finset_lem_2 {T : Finset (aux_sym_6157 ι κ φ s)} (hT : ∀ l, Sum.inl l ∈ T) (y : aux_sym_6157 ι κ φ s → ℤ)
    (F : MvPolynomial ι ℤ) :
    aux_sym_79 (aux_sym_2524 ι κ φ (m + 1) s) _ (wittDef_21 p _ y) (aux_sym_240 p (m + 1) (aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) F))) -
      ((eval (fun l => y (.inl l)) F : ℤ) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ (m + 1) s)) ∈ submoduleDef_52 p _ _ (aux_sym_5845 T) 1 := by
  refine eval_mem_of_mvpoly_ring_hom_lem_5 (AuxNs2270.aux_le_lem_303 T)
    ((((aux_sym_79 (aux_sym_2524 ι κ φ (m + 1) s) _ (wittDef_21 p _ y)).comp ((aux_sym_240 p (m + 1)).comp
      (aux_sym_2528 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p)))).toRingHom).comp (MvPolynomial.map (Int.castRingHom _))) _
    (fun l => ?_) F
  have h0 : 0 < aux_sym_2524 ι κ φ (m + 1) s (.inl l) := Nat.succ_pos m
  have e2 : aux_sym_240 (κ := κ) (φ := φ) (s := s) p (m + 1) ((aux_sym_3790 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) l).coeff 0) =
      X (aux_sym_1010 _ h0) := by
    rw [coeff_lem_32 l (Nat.succ_pos m)]
    exact rename_X _ _
  have aux_sym_7858 : ((y (.inl l) : ℤ) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ (m + 1) s)) ^ p ^ m = y (.inl l) :=
    map_intCast (iterateFrobenius (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ (m + 1) s)) p m) _
  show aux_sym_79 (aux_sym_2524 ι κ φ (m + 1) s) _ (wittDef_21 p _ y) (aux_sym_240 p (m + 1) (aux_sym_2528 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p)
    (MvPolynomial.map (Int.castRingHom _) (X l)))) - _ ∈ _
  rw [map_X, aux_sym_2528, aeval_X, map_pow, map_pow, e2, aux_eq_lem_2524, Nat.add_sub_cancel, add_pow_char_pow, aux_sym_7858,
    add_sub_cancel_left]
  have := AuxNs2270.aux_mem_lem_633 (aux_mem_lem_1106 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (ω := aux_sym_5845 T) h0 rfl 1)
  rwa [pow_one, Nat.cast_one, one_mul, aux_sym_5845, if_pos (hT l)] at this
end aux_sym_9762
open aux_sym_9762

theorem aux_lem_26961 : mvpolyPrimeCardDef_7 := by
  intro h1f ι κ φ _ _ _ n s k _ _ _ aux_sym_10046 aux_sym_4544 _ z ρ u p _ N y' hu _ _ hy i f gg E A aux_sym_2868 _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have aux_sym_6874 : ∀ v l, aux_sym_5721 (s := s) (k := k) (m + 1) z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ aux_sym_2524 ι κ φ (m + 1) s l] :=
    fun v l => (hy v l).symm.of_dvd (pow_dvd_pow _ (by unfold aux_sym_2524; split <;> omega))
  have aux_sym_1596 := (aux_lem_1880 ι κ φ (m + 1) s k (fun _ => 0) u p aux_sym_10046 (fun _ => by simp) hu).1 i i.2 f
  have iU := fun y : aux_sym_6157 ι κ φ s → ℤ => mvpoly_eval_mem_of_finset_lem_2 (p := p) (m := m) (T := aux_sym_6772 (ι := ι) (φ := φ) κ i)
    (fun l => by simp [aux_sym_6772]) y (u i f)
  generalize aux_sym_240 (κ := κ) (φ := φ) (s := s) p (m + 1) (aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) = U
    at aux_sym_1596 iU ⊢
  have h0 : 0 < aux_sym_2524 ι κ φ (m + 1) s (.inr (.inr (.inl (i, f)))) := Nat.one_pos
  have h_step_29210 := fun y => aux_eq_lem_2524 (p := p) (K := aux_sym_1256.aux_sym_7932 p) y _ h0
  have h_step_24996 := fun ω j => aux_mem_lem_1106 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at h_step_24996
  generalize (X (aux_sym_1010 _ h0) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ (m + 1) s)) = π at h_step_29210 h_step_24996
  have h_step_8706 : π ∈ submoduleDef_45 p _ _ 1 k := by
    have := AuxNs2270.aux_mem_lem_382 (h_step_24996 1 1)
    rw [pow_one] at this
    exact aux_le_lem_3160 (by simpa using hk) this
  refine aux_iff_lem_959.1 ?_
  have aux_sym_1384 : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [aux_eq_lem_7586, aux_sym_1384, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have h_step_34832 : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have h_step_50906 : π ^ j * (U - π) ^ (E - j) * A ∈ aux_sym_8139 p (aux_sym_2524 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) N :=
    AuxNs2270.aux_mem_lem_1460 (aux_sym_3570 (aux_sym_3570 (aux_mem_lem_1507 h_step_8706 j) (aux_mem_lem_1507 (Submodule.sub_mem _ aux_sym_1596 h_step_8706) _)) hA) (by
      rw [Nat.cast_sub h_step_34832]
      linarith)
  by_cases hj' : (gg + auxDef_12410 k s) * N < j
  · refine Submodule.mem_sup_right (aux_iff_lem_959.2 ⟨h_step_50906, h1f p _ _ _ _ _ _ (fun l _ => aux_sym_6874 (.inl ()) l) subset_rfl ?_⟩)
    have e : wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_5721 (κ := κ) (s := s) (k := k) (m + 1) z ρ u (.inl ())) = 0 :=
      funext fun _ => Int.cast_zero
    show π ^ j * (U - π) ^ (E - j) * A ∈ _
    rw [e, aux_eq_lem_5123, mul_assoc]
    refine AuxNs2270.aux_mem_lem_1283 (AuxNs2270.aux_le_lem_303 _)
      (AuxNs2270.aux_mem_lem_2193 (AuxNs2270.aux_mem_lem_633 (h_step_24996 _ j)) ?_) _
    rwa [aux_sym_5845, if_pos (Finset.mem_singleton_self _), mul_one]
  · have idx : ∀ y : aux_sym_6157 ι κ φ s → ℤ, y (.inr (.inr (.inl (i, f)))) = eval (fun l => y (.inl l)) (u i f) →
        π ^ j * (U - π) ^ (E - j) * A ∈ submoduleComapDef (aux_sym_2524 ι κ φ (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) y)
          (aux_sym_5845 (aux_sym_6772 κ i)) (2 * auxDef_12410 k s * N) := fun y e => by
      have h1 := AuxNs2270.aux_mem_lem_633 (h_step_24996 (aux_sym_5845 (aux_sym_6772 κ i)) 1)
      rw [pow_one, Nat.cast_one, one_mul, aux_sym_5845, if_pos (by simp [aux_sym_6772])] at h1
      refine aux_mem_lem_760 (AuxNs2270.aux_le_lem_303 _) ?_ ?_ _ _
      · rw [map_sub, h_step_29210, ← sub_sub, e]
        exact Submodule.sub_mem _ (iU y) h1
      · rw [Nat.cast_sub h_step_34832]
        linarith
    have aux_sym_7090 : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ aux_sym_7019 p (aux_sym_2524 ι κ φ (m + 1) s) N y'
        (.atom (.t (.inr (.inr (i, g))) (aux_sym_6772 κ i) (2 * auxDef_12410 k s))) := fun g =>
      aux_iff_lem_959.2 ⟨h_step_50906, h1f p _ _ _ _ _ _ (fun l _ => aux_sym_6874 (.inr (.inr (i, g))) l) subset_rfl
        (idx _ (by simp only [aux_sym_5721]))⟩
    refine Submodule.mem_sup_left (mem_of_list_lem_19 (aux_sym_7090 _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact aux_sym_7090 g

end aux_sym_5167.aux_sym_10514
