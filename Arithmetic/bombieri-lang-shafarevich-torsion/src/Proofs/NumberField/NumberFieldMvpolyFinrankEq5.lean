import Proofs.NumberField.NumberFieldMvpolyPrime3
import Proofs.MvPolynomial.MvpolyFinrankSubmoduleEq4
import Proofs.Finset.LogFinsetSumLt

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs3032.Over
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)
variable [AuxNs32]

namespace AuxNs5318
variable {ι κ : Type} {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem eq_of_mvpoly_lem_163 [Fintype ι] (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι) (i : Fin s)
    (F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n) :
    ev (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit n s) (mvpolyDef_76 (s := s) (k := k) n z ρ pl (.inr (.inl i)))
        (aux_sym_240 (κ := κ) (φ := Unit) (s := s) p n F) = ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) z F := by
  unfold aux_sym_240 ev
  rw [MvPolynomial.aeval_rename]
  congr 2
  funext v
  simp [mvpolyDef_76, aux_sym_3628.aux_decl_111, aux_sym_7958, auxDef_7101, aux_sym_2524]

theorem mem_of_mvpoly_lem_12 [Fintype ι] [Fintype κ] (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι) (i j : Fin s)
    (hij : i ≤ j) : ∀ l ∈ aux_sym_6772 κ i, mvpolyDef_76 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      mvpolyDef_76 (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
  intro l hl
  have key : aux_sym_7958 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      aux_sym_7958 (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
    rcases l with m | c | aux_sym_9256 | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [aux_sym_6772, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [aux_sym_7958, hl, le_trans hl hij]
    · rfl
  simp only [mvpolyDef_76, aux_sym_3628.aux_decl_111, key]

theorem aux_lt_lem_477 (k : ℕ) : (0 : ℝ) < AuxNs32.sz k := by exact_mod_cast (show 0 < AuxNs32.sz k by have := AuxNs32.aux_sym_7269 k; omega)

end AuxNs5318

open AuxNs5318 in
theorem aux_lem_27376 : AuxNs5318 := by
  intro h1 h_step_17385 hloc h2 h_step_256 h_step_42554 ι κ _ _ n s k hι hκ aux_sym_1930 hnk h_step_48459 p _ z ρ pl g τ γ x N dp dq hρ hp hN aux_sym_4271
    aux_sym_4142 aux_sym_3898 h_step_21135 h_step_34073 F hF
  by_contra aux_sym_8036
  obtain ⟨i, hi, G, hG, h_step_41509⟩ := ne_zero_of_prime_lem_5 p _ τ γ _ z s F hF aux_sym_8036
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  have hsk := h_step_48459.le
  have hθ := h_step_48459.pos
  have h_step_31626 := h_step_48459.count
  have h_step_28005 := aux_lt_lem_353 k s hk hsk
  have h_step_24957 : (4 * k ^ 2 + 2 * k + 1) * k ≤ AuxNs32.sz k := by
    have := AuxNs32.aux_sym_7269 k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have h_step_7190 : 0 < N := lt_of_lt_of_le (aux_lt_lem_477 k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have h_step_52682 : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  set aux_sym_5721 := mvpolyDef_76 (s := s) (k := k) n z ρ pl with hyv
  have h_step_46337 := h_step_256 ι κ n s k hι hκ aux_sym_1930 hnk h_step_48459 p z ρ pl g τ γ x N h_step_34073 (fun c => (hρ c).1) hp hN aux_sym_4271
    i' (fun _ => G) (fun _ => hG)
  have aux_sym_398 : ev (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit n s) (aux_sym_5721 (.inr (.inl L)))
      (∏ _a : Fin (aux_sym_10237 k s (i' + 1) N), aux_sym_240 (κ := κ) (φ := Unit) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [hyv, eq_of_mvpoly_lem_163 z ρ pl L G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ h_step_41509
  have hE := h_step_17385 p (aux_sym_2524 ι κ Unit n s) N aux_sym_5721 (.inr (.inl L)) (auxDef_12410 k s) (aux_sym_1660 κ n x i')
    (∏ _a : Fin (aux_sym_10237 k s (i' + 1) N), aux_sym_240 (κ := κ) (φ := Unit) (s := s) p n G) aux_sym_398 hθ
    (fun R hR => h_step_46337 R
      (mem_of_prime_finset_lem_6 p _ (aux_sym_6772 (ι := ι) (φ := Unit) κ i') h_step_7190.le (aux_le_lem_3134 hθ _) hR).1
      (mem_of_prime_finset_lem_6 p _ (aux_sym_6772 (ι := ι) (φ := Unit) κ i') h_step_7190.le (aux_le_lem_645 k s _) hR).2)
  have hL : (aux_sym_7815.atom (AuxNs4792.t (.inr (.inl L)) Finset.univ (auxDef_12410 k s)) :
      aux_sym_7815 (AuxNs4792 (aux_sym_6157 ι κ Unit s) (aux_sym_10993 ι s (aux_sym_1120 ι n s k)))) = aux_sym_10233 κ n L := by
    simp only [aux_sym_10233, L, finset_lem_13 hs]
  rw [hL] at hE
  have h_step_13491 := h_step_42554 h1 hloc h2 ι κ n s k hι hκ aux_sym_1930 hnk h_step_48459 p z ρ pl x N dp dq hρ hp hN aux_sym_4271
    aux_sym_4142 aux_sym_3898 h_step_21135 i'
  have h_step_4910 : submoduleDef_144 p (aux_sym_2524 ι κ Unit n s) N aux_sym_5721 (aux_sym_10233 κ n i') ≤ submoduleDef_144 p (aux_sym_2524 ι κ Unit n s) N aux_sym_5721 (aux_sym_10233 κ n L) := by
    have hsub : aux_sym_6772 (ι := ι) (φ := Unit) κ i' ⊆ aux_sym_6772 (ι := ι) (φ := Unit) κ L := by
      rw [show aux_sym_6772 (ι := ι) (φ := Unit) κ L = Finset.univ from finset_lem_13 hs]; exact Finset.subset_univ _
    have hc := hloc p (aux_sym_2524 ι κ Unit n s) (aux_sym_5721 (.inr (.inl i'))) (aux_sym_5721 (.inr (.inl L)))
      (aux_sym_6772 (ι := ι) (φ := Unit) κ i') (aux_sym_6772 (ι := ι) (φ := Unit) κ L) (auxDef_12410 k s * N)
      (fun l hl j _ => by rw [hyv, mem_of_mvpoly_lem_12 z ρ pl i' L h_step_52682 l hl]) hsub
    exact Submodule.comap_mono hc
  have aux_sym_9197 := h1 p (aux_sym_2524 ι κ Unit n s) N aux_sym_5721 (aux_sym_10233 κ n L) (aux_sym_10233 κ n i') (aux_sym_1660 κ n x i')
  have aux_sym_6647 := aux_sym_9197.2.2.2.2.1 h_step_4910
  have h_step_35581 := aux_sym_9197.2.2.2.2.2.1
  have hcard := card_le_lem_430 (ι := ι) (κ := κ) (φ := Unit) hι hκ (by simp only [Fintype.card_unit]; omega) hnk hsk
  have hb : (Fintype.card (aux_sym_384 (aux_sym_2524 ι κ Unit n s)) : ℝ) ≤ N :=
    (Nat.cast_le.2 (hcard.trans h_step_24957)).trans hN
  have hR := finrank_card_le_lem_3 (p := p) (dep := aux_sym_2524 ι κ Unit n s) (K := aux_sym_1256.aux_sym_7932 p) hθ h_step_7190 hb
  have hD := finrank_lt_of_prime_lem p (aux_sym_2524 ι κ Unit n s) h_step_7190
  have aux_sym_8976 : (auxDef_12410 k s / 2) ^ Fintype.card (aux_sym_384 (aux_sym_2524 ι κ Unit n s)) ≤
      (Module.finrank (aux_sym_1256.aux_sym_7932 p) (submoduleDef_41 p (aux_sym_2524 ι κ Unit n s) (aux_sym_1256.aux_sym_7932 p) 1 (auxDef_12410 k s * N)) : ℝ) /
        Module.finrank (aux_sym_1256.aux_sym_7932 p) (aux_sym_5392 p (aux_sym_2524 ι κ Unit n s) (aux_sym_1256.aux_sym_7932 p) N) :=
    (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have h_step_16523 : aux_sym_8628 k s (i' : ℕ) / (AuxNs32.sz k : ℝ) ≤ aux_sym_8628 k s s / (AuxNs32.sz k : ℝ) :=
    div_le_div_of_nonneg_right (aux_le_lem_372 (by simp only [i']; omega)) (aux_lt_lem_477 k).le
  linarith

end aux_sym_5167.aux_sym_10514.AuxNs3032.Over
