module
public import Proofs.MvPolynomial.MvpolySubmoduleIdeal30

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

private theorem aux_mem_lem_1748 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep}
    {γ γ' : ℝ} (h : Q ∈ submoduleDef_45 p dep (aux_sym_1256.aux_sym_7932 p) 1 γ) (hγ : γ ≤ γ') : Q ∈ submoduleDef_45 p dep (aux_sym_1256.aux_sym_7932 p) 1 γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h a ha).trans hγ

private theorem aux_mem_lem_2213 {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 1 ≤ n)
    (l : ι) : aux_sym_2528 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) (X l) ∈ submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) 1 1 := by
  have h := mem_of_mvpoly_lem_114 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (dep := fun _ : ι => n) (fun _ => hn)
    (isHomogeneous_X (aux_sym_1256.aux_sym_7932 p) l)
  exact aux_sym_6919.2 fun a ha => (aux_iff_lem_956.1 h a ha).trans_le (by norm_num)

private theorem mem_of_prime_lem_25 {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype κ] [DecidableEq κ] {n k l : ℕ}
    (hn : 1 ≤ n) (r : aux_sym_3628 p κ (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n)) (j : κ) (hl : 1 ≤ l) (hlk : l ≤ k) :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) r (aux_sym_2528 p (fun _ : κ => n) (aux_sym_1256.aux_sym_7932 p) (X j)) ^ l ∈
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k r := by
  have h := mem_of_mvpoly_lem_114 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (dep := fun _ : κ => n) (fun _ => hn)
    ((isHomogeneous_X (aux_sym_1256.aux_sym_7932 p) j).pow l)
  refine Submodule.mem_map.2 ⟨aux_sym_2528 p (fun _ : κ => n) (aux_sym_1256.aux_sym_7932 p) (X j ^ l), Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine aux_iff_lem_1923.2 fun a ha => ?_
    rw [aux_iff_lem_956.1 h a ha, one_mul]
    exact_mod_cast hl
  · refine aux_sym_6919.2 fun a ha => ?_
    rw [aux_iff_lem_956.1 h a ha, one_mul]
    exact_mod_cast hlk
  · rw [AlgHom.toLinearMap_apply, map_pow, map_pow]

private theorem of_mvpoly_prime_lem_15 {p : ℕ} [Fact p.Prime] {n R : ℕ} (hn : 1 ≤ n) (F : MvPolynomial (Fin 2) ℤ) :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_9981 R => n) (mvpolyPrimeAevalDef_18 p n R F)
        (aux_sym_2528 p (fun _ : auxDef_9981 R => n) (aux_sym_1256.aux_sym_7932 p) (X (Sum.inl 1))) =
      aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (X (Sum.inl 1)) -
        aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (X (Sum.inl 3)) *
          aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (X (Sum.inl 4)) := by
  have h0 : 0 < n := hn
  have hrel : mvpolyPrimeAevalDef_18 p n R F (Sum.inl 1) =
      aux_sym_3790 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (Sum.inl 1) -
        aux_sym_3790 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (Sum.inl 3) *
          aux_sym_3790 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (Sum.inl 4) := by
    simp [mvpolyPrimeAevalDef_18, mvpolyDef_196]
  have hX : (aux_sym_3790 p (fun _ : auxDef_9981 R => n) (aux_sym_1256.aux_sym_7932 p) (Sum.inl 1)).coeff 0 =
      X (⟨(Sum.inl 1, 0), h0⟩ : aux_sym_384 fun _ : auxDef_9981 R => n) := by
    simp only [aux_sym_3790, WittVector.coeff_mk, h0, dite_true]
    rfl
  have aux_sym_398 : ∀ q : ℕ, ev (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_9981 R => n) (mvpolyPrimeAevalDef_18 p n R F)
      (X (⟨(Sum.inl 1, 0), h0⟩ : aux_sym_384 fun _ : auxDef_9981 R => n) ^ q) =
        WittVector.constantCoeff (mvpolyPrimeAevalDef_18 p n R F (Sum.inl 1)) ^ q := fun q =>
    (map_pow _ _ q).trans (congrArg (· ^ q) (aux_lem_23598 _ _))
  simp only [aux_sym_2528, aeval_X]
  rw [hX]
  refine (aux_sym_398 _).trans ?_
  rw [hrel, map_sub, map_mul, sub_pow_char_pow, mul_pow]
  rfl

private theorem submodule_mem_of_mvpoly_prime_lem_2 {p : ℕ} [Fact p.Prime] {n k R K : ℕ} (F : MvPolynomial (Fin 2) ℤ)
    {B : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_7383 R => n} (hn : 1 ≤ n) (h_step_15953 : K ≤ k)
    (hB : B ∈ submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 ((k - K : ℕ) : ℝ)) :
    aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (X (Sum.inl 1)) ^ K * B ∈
      (Submodule.span (aux_sym_1256.aux_sym_7932 p) {aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (X (Sum.inl 3)) ^ K} ⊔
        aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyPrimeAevalDef_18 p n R F)) * submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 k := by
  set y := aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (X (Sum.inl 1)) with hy
  set a := aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (X (Sum.inl 3)) with ha
  set b := aux_sym_2528 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (X (Sum.inl 4)) with hb
  set ρ := ev (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_9981 R => n) (mvpolyPrimeAevalDef_18 p n R F)
    (aux_sym_2528 p (fun _ : auxDef_9981 R => n) (aux_sym_1256.aux_sym_7932 p) (X (Sum.inl 1))) with hρ
  have h_step_39170 : ρ = y - a * b := of_mvpoly_prime_lem_15 hn F
  have hab : a * b = -ρ + y := by
    rw [h_step_39170]
    ring
  have aux_sym_8526 : y ^ K * B = a ^ K * (b ^ K * B) - ∑ m ∈ Finset.range K,
      ((-1) ^ (m + 1) * (K.choose (m + 1) : ℤ)) • (ρ ^ (m + 1) * (y ^ (K - (m + 1)) * B)) := by
    have h1 : a ^ K * (b ^ K * B) = (-ρ + y) ^ K * B := by rw [← hab, mul_pow, mul_assoc]
    have h2 : ∀ m ∈ Finset.range K, (-ρ) ^ (m + 1) * y ^ (K - (m + 1)) * (K.choose (m + 1) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_7383 R => n) * B =
        ((-1) ^ (m + 1) * (K.choose (m + 1) : ℤ)) • (ρ ^ (m + 1) * (y ^ (K - (m + 1)) * B)) := by
      intro m _
      rw [zsmul_eq_mul]
      push_cast
      ring
    rw [h1, add_pow, Finset.sum_range_succ', add_mul, Finset.sum_mul, ← Finset.sum_congr rfl h2]
    simp
  rw [aux_sym_8526]
  refine Submodule.sub_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
    (aux_mem_lem_1748 (aux_sym_3570 (aux_mem_lem_1507 (aux_mem_lem_2213 hn _) K) hB) ?_)) (Submodule.sum_mem _ fun m hm => ?_)
  · rw [mul_one, ← Nat.cast_add]
    exact_mod_cast (by omega : K + (k - K) ≤ k)
  · have h_step_50450 := Finset.mem_range.1 hm
    refine zsmul_mem (Submodule.mul_mem_mul (Submodule.mem_sup_right
      (mem_of_prime_lem_25 hn (mvpolyPrimeAevalDef_18 p n R F) (Sum.inl 1) (by omega) (by omega)))
      (aux_mem_lem_1748 (aux_sym_3570 (aux_mem_lem_1507 (aux_mem_lem_2213 hn _) _) hB) ?_)) _
    rw [mul_one, ← Nat.cast_add]
    exact_mod_cast (by omega : K - (m + 1) + (k - K) ≤ k)

theorem aux_lem_7334 : mvpolySubmodulePrimeDef_3 := by
  intro p _ n k R K F B hn h_step_15953 hB
  simp only [MvPolynomial.map_X]
  exact submodule_mem_of_mvpoly_prime_lem_2 F hn h_step_15953 hB

end aux_sym_5167.AuxNs191
