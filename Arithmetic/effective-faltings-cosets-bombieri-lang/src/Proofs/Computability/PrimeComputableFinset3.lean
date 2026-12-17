module
public import Proofs.Computability.PrimeExpComputable
public import Proofs.Computability.PrimeLogComputable
public import Proofs.General.LogSqrtListLe
public import Proofs.Prime.CoprimeListProd
public import Proofs.Prime.PrimeFinsetListLe
public import Proofs.NumberField.NumberFieldPolyCoeffLe2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

def auxDef_2342 (aux_sym_5555 h_step_50384 : ℕ) : ℕ :=
  max (auxDef_2451 aux_sym_5555) (max (auxDef_445 h_step_50384) (max auxDef_9254 2))

theorem aux_le_lem_5336 {aux_sym_5555 aux_sym_1630 h_step_50384 h_step_42544 : ℕ} (h2 : aux_sym_5555 ≤ aux_sym_1630) (h_step_40367 : h_step_50384 ≤ h_step_42544) :
    auxDef_2342 aux_sym_5555 h_step_50384 ≤ auxDef_2342 aux_sym_1630 h_step_42544 :=
  max_le_max (aux_mono_lem_45 h2) (max_le_max (aux_mono_lem_116 h_step_40367) le_rfl)

theorem computable_lem_10 : Primrec₂ auxDef_2342 :=
  Primrec.nat_max.comp (computable_lem_86.comp Primrec.fst)
    (Primrec.nat_max.comp (computable_lem_431.comp Primrec.snd) (Primrec.const _))

theorem lt_of_list_prod_lem_2 {K : ℕ → ℕ → ℕ → ℕ} (hK : polyCoeffEvalDef_5 K) {n : ℕ} {l : List ℕ}
    (hl : ∀ a ∈ l, 2 ≤ a ∧ a + 2 ≤ n) (aux_sym_8200 : (l.map Nat.factorial).prod = n.factorial) :
    n < auxDef_2342 (K 2 2 1) (K 100 (Nat.factorial 100) 1) := by
  refine lt_of_not_ge fun hle => ?_
  simp only [auxDef_2342, max_le_iff] at hle
  obtain ⟨h1, h2, h3, h4⟩ := hle
  obtain ⟨m, b, l', hm, hmn, -, aux_sym_4348, hbl, hl', h_step_38865⟩ := list_prod_le_lem h4 hl aux_sym_8200
  have hp : ∀ p : ℕ, p.Prime → p ∣ n.descFactorial m → p ≤ b := by
    intro p pp hd
    rw [← h_step_38865] at hd
    exact le_of_prime_list_lem (fun a ha => (hl' a ha).2) pp hd
  have hdvd : b.factorial ∣ n.descFactorial m := by
    rw [← h_step_38865]
    exact List.dvd_prod (List.mem_map.2 ⟨b, hbl, rfl⟩)
  rcases lt_or_ge m 100 with h_step_40919 | h_step_40919
  · exact of_prime_lem_116 hK n m b h1 hm h_step_40919 hmn hp hdvd
  rcases le_or_gt (m : ℝ) (10 * Real.logb 2 n) with aux_sym_5417 | aux_sym_5417
  · exact of_prime_lem_117 hK n m b h2 h_step_40919 hmn aux_sym_5417 hp hdvd
  · exact of_list_prod_lem n m b l' h3 hmn aux_sym_4348 aux_sym_5417 hl' hbl h_step_38865

theorem aux_lem_8489 {K : ℕ → ℕ → ℕ → ℕ} (hK : polyCoeffEvalDef_5 K) :
    listProdDef_8 := by
  refine Set.Finite.subset
    (Finset.range (auxDef_2342 (K 2 2 1) (K 100 (Nat.factorial 100) 1))).finite_toSet ?_
  rintro n ⟨l, hl, aux_sym_8200⟩
  simpa using lt_of_list_prod_lem_2 hK hl aux_sym_8200

theorem computable_lem_14 {α : Type} [Primcodable α] {aux_sym_5555 h_step_50384 : α → ℕ} (h2 : Computable aux_sym_5555)
    (h_step_40367 : Computable h_step_50384) : Computable fun x => auxDef_2342 (aux_sym_5555 x) (h_step_50384 x) :=
  computable_lem_10.to_comp.comp h2 h_step_40367

theorem computable_lem_782 {α : Type} [Primcodable α] {K : α → ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : α × ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Computable fun x => auxDef_2342 (K x 2 2 1) (K x 100 (Nat.factorial 100) 1) := by
  have h2 : Computable fun x => K x 2 2 1 :=
    hK.comp (Computable.pair Computable.id (Computable.const ((2, 2, 1) : ℕ × ℕ × ℕ)))
  have h_step_40367 : Computable fun x => K x 100 (Nat.factorial 100) 1 :=
    hK.comp (Computable.pair Computable.id
      (Computable.const ((100, Nat.factorial 100, 1) : ℕ × ℕ × ℕ)))
  exact computable_lem_14 h2 h_step_40367

theorem aux_lem_30411 : auxDef_12369 := fun h =>
  (aux_exists_lem_470 h).elim fun _ hK =>
    aux_lem_8489 hK

end AuxNs3019
