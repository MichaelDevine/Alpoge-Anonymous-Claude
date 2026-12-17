import Proofs.NumberField.NumberFieldMvpolyPrime3
import Proofs.WittVector.WittMvpolySubmodule48

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs3032.Over
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxStruct12 aux_sym_10514.aux_sym_9762 aux_sym_10514.AuxNs4199
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

section aux_sym_4681
variable {L V : Type} [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ}
  {y : V → L → AuxNs265 p}

variable (p dep N y) in
private def submoduleDef_71 (w : aux_sym_4249.AuxNs4096.aux_sym_7815 (AuxNs4792 L V)) : Submodule (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep) :=
  (submoduleDef_144 p dep N y w).map (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N).subtype

private theorem aux_iff_lem_1855 {w : aux_sym_4249.AuxNs4096.aux_sym_7815 (AuxNs4792 L V)} {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep} :
    Q ∈ submoduleDef_71 p dep N y w ↔ auxDef_8905 p dep N y w Q :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

private theorem aux_eq_lem_7750 (w w' : aux_sym_4249.AuxNs4096.aux_sym_7815 (AuxNs4792 L V)) :
    submoduleDef_71 p dep N y (w ⊓ w') = submoduleDef_71 p dep N y w ⊔ submoduleDef_71 p dep N y w' :=
  Submodule.map_sup _ _ _

private theorem mem_of_list_lem_5 {w : aux_sym_4249.AuxNs4096.aux_sym_7815 (AuxNs4792 L V)} {l : List (aux_sym_4249.AuxNs4096.aux_sym_7815 (AuxNs4792 L V))}
    {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep} (h : Q ∈ submoduleDef_71 p dep N y w) (hl : ∀ x ∈ l, Q ∈ submoduleDef_71 p dep N y x) :
    Q ∈ submoduleDef_71 p dep N y (.listDef_3 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := aux_iff_lem_1855.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := aux_iff_lem_1855.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact aux_iff_lem_1855.2 ⟨h1, h2, h3⟩

private theorem mem_of_finset_lem_23 {v : V} {T : Finset L} {θ : ℝ} {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep}
    (h : Q ∈ aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N) (hQ : Q ∈ submoduleComapDef dep (aux_sym_1256.aux_sym_7932 p) (y v) (aux_sym_5845 T) (θ * N)) :
    Q ∈ submoduleDef_71 p dep N y (.atom (.t v T θ)) :=
  aux_iff_lem_1855.2 ⟨h, hQ⟩
end aux_sym_4681

private theorem coeff_of_prime_lem {L : Type} {dep : L → ℕ} {p : ℕ} [Fact p.Prime] (y : aux_sym_3628 p L (aux_sym_1256.aux_sym_7932 p)) (l : L)
    (h : 0 < dep l) : aux_sym_79 dep (aux_sym_1256.aux_sym_7932 p) y (X (aux_sym_1010 l h)) = C ((y l).coeff 0) + X (aux_sym_1010 l h) := by
  rw [aux_sym_79, ev, aeval_X]
  show ((aux_sym_3628.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep) y + aux_sym_3790 p dep (aux_sym_1256.aux_sym_7932 p) : aux_sym_3628 p L _) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, coeff_lem_32 l h]
  rfl

private theorem coeff_eq_of_witt_prime_lem_2 {p : ℕ} [Fact p.Prime] {w : AuxNs265 p} (hw : WittVector.frobenius w = w) (j : ℕ) :
    w.coeff 0 ^ p ^ j = w.coeff 0 := by
  induction j with
  | zero => rw [pow_zero, pow_one]
  | succ j ih => rw [pow_succ, pow_mul, ih, ← WittVector.coeff_frobenius_charP, hw]

theorem aux_lem_14409 [AuxNs32] : AuxNs1013 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N i gg E A aux_sym_2868 _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have hm0 : 0 < aux_sym_2524 ι κ Unit (m + 1) s (.inl (pl i)) := Nat.succ_pos m
  have h0 : 0 < aux_sym_2524 ι κ Unit (m + 1) s (.inr (.inr (.inl (i, ())))) := Nat.one_pos
  have aux_sym_1384 : aux_sym_240 (κ := κ) (φ := Unit) (s := s) p (m + 1) (aux_sym_2528 p _ _ (X (pl i))) = X (aux_sym_1010 _ hm0) ^ p ^ m := by
    rw [aux_sym_2528, aeval_X, map_pow, coeff_lem_32 (pl i) (Nat.succ_pos m), Nat.add_sub_cancel]
    exact congrArg (· ^ p ^ m) (rename_X _ _)
  rw [aux_sym_1384]
  have aux_sym_1596 := fun ω j => aux_mem_lem_1106 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (ω := ω) hm0 rfl j
  have h_step_24996 := fun ω j => aux_mem_lem_1106 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at h_step_24996
  have h_step_8706 : (X (aux_sym_1010 _ h0) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit (m + 1) s)) ∈ submoduleDef_45 p _ _ 1 k := by
    have := AuxNs2270.aux_mem_lem_382 (h_step_24996 1 1)
    rw [pow_one] at this
    exact aux_le_lem_3160 (by simpa using hk) this
  have h_step_13196 : (X (aux_sym_1010 _ hm0) ^ p ^ m : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit (m + 1) s)) ∈ submoduleDef_45 p _ _ 1 k := by
    have := AuxNs2270.aux_mem_lem_382 (aux_sym_1596 1 1)
    rw [pow_one] at this
    exact aux_le_lem_3160 (by simpa using hk) this
  have iU : ∀ g : ι → Fin (aux_sym_1120 ι (m + 1) s k + 1), aux_sym_79 (aux_sym_2524 ι κ Unit (m + 1) s) (aux_sym_1256.aux_sym_7932 p)
      (mvpolyDef_76 (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
      (X (aux_sym_1010 _ hm0) ^ p ^ m - X (aux_sym_1010 _ h0)) ∈ submoduleDef_52 p _ _ (aux_sym_5845 (aux_sym_6772 κ i)) 1 := fun g => by
    have aux_sym_2748 : mvpolyDef_76 (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inl (pl i)) =
        ((g (pl i) : ℕ) : AuxNs265 p) := by
      show (⇑WittVector.frobenius)^[m + 1 - (m + 1)] _ = _
      rw [Nat.sub_self]
      rfl
    have aux_sym_10172 : mvpolyDef_76 (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inl (i, ())))) =
        ((g (pl i) : ℕ) : AuxNs265 p) :=
      Function.iterate_fixed (map_natCast _ _) _
    have hw : WittVector.frobenius ((g (pl i) : ℕ) : AuxNs265 p) = ((g (pl i) : ℕ) : AuxNs265 p) := map_natCast _ _
    rw [map_sub, map_pow, coeff_of_prime_lem, coeff_of_prime_lem, aux_sym_2748, aux_sym_10172, add_pow_char_pow, ← map_pow, coeff_eq_of_witt_prime_lem_2 hw,
      add_sub_add_left_eq_sub]
    have h1 := AuxNs2270.aux_mem_lem_633 (aux_sym_1596 (aux_sym_5845 (aux_sym_6772 κ i)) 1)
    have h2 := AuxNs2270.aux_mem_lem_633 (h_step_24996 (aux_sym_5845 (aux_sym_6772 κ i)) 1)
    rw [pow_one, Nat.cast_one, one_mul, aux_sym_5845, ite_eq_left (by simp [aux_sym_6772])] at h1 h2
    exact Submodule.sub_mem _ h1 h2
  have aux_sym_3129 : mvpolyDef_76 (s := s) (k := k) (m + 1) z ρ pl (.inl ()) = 0 :=
    funext fun _ => Function.iterate_fixed (map_zero _) _
  generalize (X (aux_sym_1010 _ hm0) ^ p ^ m : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit (m + 1) s)) = U at h_step_13196 iU ⊢
  generalize (X (aux_sym_1010 _ h0) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit (m + 1) s)) = π at h_step_24996 h_step_8706 iU ⊢
  refine aux_iff_lem_1855.1 ?_
  have aux_sym_1384 : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [aux_eq_lem_7750, aux_sym_1384, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have h_step_34832 : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have h_step_50906 : π ^ j * (U - π) ^ (E - j) * A ∈ aux_sym_8139 p (aux_sym_2524 ι κ Unit (m + 1) s) (aux_sym_1256.aux_sym_7932 p) N :=
    AuxNs2270.aux_mem_lem_1460 (aux_sym_3570 (aux_sym_3570 (aux_mem_lem_1507 h_step_8706 j) (aux_mem_lem_1507 (Submodule.sub_mem _ h_step_13196 h_step_8706) _)) hA) (by
      rw [Nat.cast_sub h_step_34832]
      linarith)
  by_cases hj' : (gg + auxDef_12410 k s) * N < j
  · refine Submodule.mem_sup_right (mem_of_finset_lem_23 h_step_50906 ?_)
    rw [aux_sym_3129, aux_eq_lem_5123, mul_assoc]
    refine AuxNs2270.aux_mem_lem_1283 (AuxNs2270.aux_le_lem_303 _)
      (AuxNs2270.aux_mem_lem_2193 (AuxNs2270.aux_mem_lem_633 (h_step_24996 _ j)) ?_) _
    rwa [aux_sym_5845, ite_eq_left (Finset.mem_singleton_self _), mul_one]
  · have aux_sym_7090 : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ submoduleDef_71 p _ N (mvpolyDef_76 (s := s) (k := k) (m + 1) z ρ pl)
        (.atom (.t (.inr (.inr (i, g))) (aux_sym_6772 κ i) (2 * auxDef_12410 k s))) := fun g =>
      mem_of_finset_lem_23 h_step_50906 (aux_mem_lem_760 (AuxNs2270.aux_le_lem_303 _) (iU g) (by
        rw [Nat.cast_sub h_step_34832]
        linarith) _ _)
    refine Submodule.mem_sup_left (mem_of_list_lem_5 (aux_sym_7090 _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact aux_sym_7090 _

end aux_sym_5167.aux_sym_10514.AuxNs3032.Over
