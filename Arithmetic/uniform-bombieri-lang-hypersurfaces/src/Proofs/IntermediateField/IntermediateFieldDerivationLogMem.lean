import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom20
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEqZero12

set_option autoImplicit false
namespace AuxNs2186.AuxNs2926.C
open IntermediateField Set aux_sym_9017 AuxNs5267.aux_sym_2504.J AuxNs2186.W AuxNs2186.AuxNs2661.W
open aux_sym_10583 (Over)

theorem aux_sym_5928 (aux_sym_1979 : AuxNs2186.W.auxDef_1839) (aux_sym_5807 : aux_sym_9017.AuxNs4880) {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {u : σ → K}
    {E : σ → Derivation k K K} (f : AuxStruct153 u E) {T : Finset K} (aux_sym_8380 : 0 ∉ T) {O : ValuationSubring K} (o : Over k O) :
    ∃ (A : Finset K) (β : K) (h : σ → K), (∀ b ∈ A, b ∈ O) ∧ aux_sym_9729 k (T : Set K) A β h := by
  obtain ⟨c, -, hc⟩ := aux_sym_1979
  have f' := aux_lem_8884 f (Fintype.equivFin σ).symm
  obtain ⟨s, θ, a, b, d, e, g⟩ := aux_decl_135 aux_sym_5807 f' T
  obtain ⟨Ξ, -, -, aux_sym_3836⟩ := hc s _ k K _ θ T ⟨a, f'.tb, b, d, e, aux_sym_8380, fun t m => g t (by simpa using m)⟩
  obtain ⟨A, β, h, -, m, ⟨p, q, D, aux_sym_9992, r⟩⟩ := aux_sym_3836 O o
  exact ⟨A, β, h ∘ Fintype.equivFin σ, m, ⟨p.1, p.2.1, fun i => p.2.2 _⟩, fun O o m v t ht => q O o m v t (ht.imp_right fun x => range_comp_subset_range _ _ x),
    _, aux_lem_8884 aux_sym_9992 _, fun i => r _⟩

theorem aux_sym_1166 (aux_sym_1979 : AuxNs2186.W.auxDef_1839) (aux_sym_4050 : AuxNs2186.W.finsetDef_265) (aux_sym_5353 : AuxNs2186.W.auxDef_4493) (aux_sym_8515 : AuxNs2186.W.auxDef_4557) (aux_sym_2234 : AuxNs2186.mvpolyAevalDef_88) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_9242 : aux_sym_9017.auxDef_14280) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_1508 : aux_sym_9017.auxDef_13631)
    (aux_sym_9394 : aux_sym_9017.cardDef_144) (aux_sym_5807 : aux_sym_9017.AuxNs4880) (log : aux_sym_9017.auxDef_13449) : AuxNs2186.C.finsetDef_356 := by
  intro k _ _ L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε w Δ _ lo cs f d p aux_sym_4713 f' A μ g m m0 ⟨_, _, ⟨aux_sym_9707, D, aux_sym_9992, aux_sym_4428⟩, aux_sym_10271, only⟩ ⟨T, hT⟩ one aux_sym_7426
  obtain rfl : D = E := (aux_sym_7649 k L f.fg σ u f.tb).1.unique aux_sym_9992 f
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  have u0 := f.tb.1.ne_zero i
  have int : AuxStruct101 k A (u i ^ (m + 1) * g) := aux_sym_4050 k L f.fg σ u D f A (AuxNs6587.W.aux_sym_299 f.tb aux_sym_9707) _ fun U pa => by
    have h_step_24557 := fun a => (aux_sym_5353 k L f.fg σ A U (D a) pa).1 (aux_sym_4527 k A) (fun b => of_finset_lem_39) (eq_of_finset_lem_409 f.tb aux_sym_9707)
    obtain ⟨aux_sym_2832, t, j, dt, -⟩ := pa
    obtain ⟨o, -, ⟨π, q⟩, -⟩ := aux_sym_1466 k L f.fg σ U t j dt
    have aux_sym_2110 := (aux_sym_2234 k L f.fg σ u D f U u o.2 ⟨fun j => aux_sym_2832 _ (aux_sym_9707 j), D, f, fun a => h_step_24557 a fun x hx => ⟨hx U o.2 aux_sym_2832, aux_sym_4428 a x hx⟩⟩).2.1
    simp only [aux_eq_lem_8520 f, map_one, one_pow, mul_one] at aux_sym_2110
    have a := aux_lem_566 (aux_sym_7426 U o π q)
    rcases ((U.valuation_le_one_iff _).2 (aux_sym_2832 _ (aux_sym_9707 i))).eq_or_lt with e | l
    · rw [one U o aux_sym_2832 e, aux_sym_1897, pow_zero, mul_one, aux_sym_2110] at a
      exact mul_mem (pow_mem (aux_sym_2832 _ (aux_sym_9707 i)) _) ((U.valuation_le_one_iff _).1 a)
    · refine (U.valuation_le_one_iff _).1 (le_trans ?_ ((aux_sym_2110 _ _ _).1 (aux_lem_635 q a)))
      rw [mul_comm, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul' le_rfl (pow_le_pow_left' (q.2.2 _ l) _)
  have h_step_54488 : Over k O := fun c => (cs c).1
  refine ⟨fun U n o => ?_, int O h_step_54488 aux_sym_10271, fun P o π q => ?_⟩
  · have pl : (∀ a ∈ A, a ∈ U) → aux_sym_6738 D U 1 (u i)⁻¹ 1 := fun aux_sym_2832 => (aux_sym_308 aux_sym_7649 aux_sym_1466 aux_sym_9242 aux_sym_1508 f o fun j => aux_sym_2832 _ (aux_sym_9707 j)).resolve_right fun x => n (only U aux_sym_2832 x)
    refine ⟨fun π q => ?_, pl⟩
    rw [aux_lem_17597]
    by_cases aux_sym_2832 : ∀ a ∈ A, a ∈ U
    · have := ((pl aux_sym_2832).pow (m + 1)).smul (g' := u i ^ (m + 1) * g * π ^ m) (γ' := 1) (by
        rw [one_pow, mul_one, U.valuation_le_one_iff]
        exact mul_mem (int U o.2 aux_sym_2832) (pow_mem ((U.valuation_le_one_iff _).1 q.2.1.le) _))
      rwa [mul_one, mul_comm, mul_assoc, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ u0)] at this
    · obtain ⟨a, x⟩ := not_forall.1 aux_sym_2832
      obtain ⟨ha, x⟩ := Classical.not_imp.1 x
      exact aux_lem_13915 q x (aux_lem_9461 (aux_lem_635 q (aux_sym_7426 U o π q)) ⟨a, ha⟩)
  rw [aux_lem_17597]
  obtain ⟨Q, hQ⟩ := comp φ P
  have h_step_12336 : Over k Q := fun c => (hQ _).2 ⟨(cs c).1, (cs c).2 ▸ o.2 c⟩
  have h_step_13331 : π ∈ P := (P.valuation_le_one_iff _).1 q.2.1.le
  by_cases aux_sym_4464 : ∀ a ∈ A, a ∈ Q
  · refine aux_lem_27432 f' (fun j => ?_) (mul_mem ((hQ _).1 (int Q h_step_12336 aux_sym_4464)).2 (pow_mem h_step_13331 _))
    obtain ⟨j, rfl⟩ := ε.surjective j
    exact (aux_sym_4713 j).2 ▸ ((hQ _).1 (aux_sym_4464 _ (aux_sym_9707 j.1))).2
  obtain ⟨a, x⟩ := not_forall.1 aux_sym_4464
  obtain ⟨ha, x⟩ := Classical.not_imp.1 x
  classical
  obtain ⟨B, β, h, h_step_36986, aux_sym_1771⟩ := aux_sym_5928 aux_sym_1979 aux_sym_5807 f (Finset.notMem_erase 0 T) h_step_12336
  obtain ⟨D', aux_sym_10434, -⟩ := aux_sym_1771.aux_sym_1508
  have aux_sym_9461 := ((aux_sym_7649 k L f.fg σ h aux_sym_10434.tb).2 u D f).1
  have H : AuxStruct101 k B (a * g * ((∏ j, h j) / aux_sym_7980 D h) ^ (m + 1)) := aux_sym_4050 k L f.fg σ u D f B (AuxNs6587.W.aux_sym_299 aux_sym_10434.tb aux_sym_1771.mem.2.2) _ fun U pa => by
    obtain ⟨c1, c2⟩ := (aux_sym_8515 k L f.fg σ h D' aux_sym_10434 _ B β aux_sym_1771).2 U pa
    obtain ⟨aux_sym_3506, t, j, dt, -⟩ := pa
    obtain ⟨o, -, ⟨π, q⟩, -⟩ := aux_sym_1466 k L f.fg σ U t j dt
    rcases ((U.valuation_le_one_iff _).2 (aux_sym_3506 _ aux_sym_1771.mem.1)).eq_or_lt with e | l
    · have b := aux_lem_9461 (aux_sym_7426 U o π q) ⟨a, ha⟩
      rw [hT U o fun t m => ?_, aux_sym_1897, pow_zero, mul_one, (aux_sym_2234 k L f.fg σ u D f U h o.2 (c1 e)).2.1, one_mul, ← map_pow,
        ← AuxNs6587.W.aux_sym_3308 (pow_ne_zero _ aux_sym_9461)] at b
      · rw [div_pow, mul_div_left_comm]
        exact mul_mem (pow_mem (prod_mem fun j _ => aux_sym_3506 _ (aux_sym_1771.mem.2.2 j)) _) b
      · by_cases z : t = 0
        · exact z ▸ U.zero_mem
        · exact (U.valuation_le_one_iff _).1 (aux_sym_1771.unit U o.2 aux_sym_3506 e t (Or.inl (Finset.mem_erase.2 ⟨z, m⟩))).le
    · exact aux_sym_6360 aux_sym_7649 aux_sym_1466 aux_sym_9394 f aux_sym_10434 dt (c2 l) fun π q => (mul_assoc a g _).symm ▸ aux_lem_9461 (aux_lem_635 q (aux_sym_7426 U o π q)) ⟨a, ha⟩
  obtain ⟨h_step_21794, HP⟩ := (hQ _).1 (H Q h_step_12336 h_step_36986)
  obtain ⟨r, aux_sym_5656, hr⟩ := aux_decl_831 aux_sym_7649 aux_sym_1466 aux_sym_9242 aux_sym_1508 log φ lo ε cs f d p aux_sym_4713 f' (fun b => ((hQ _).1 (h_step_36986 _ (aux_sym_1771.mem.2.2 b))).1) aux_sym_10434.tb.1.ne_zero
  refine aux_lem_13915 q (a := φ ⟨a, aux_sym_10271 a ha⟩) (fun y => x ((hQ a).2 ⟨_, y⟩)) ?_
  have := ((hr P π o q).pow (m + 1)).smul (γ' := 1) (by rw [one_pow, mul_one]; exact (P.valuation_le_one_iff _).2 HP)
  rw [mul_one, mul_pow, ← mul_assoc, ← map_pow, ← map_mul] at this
  rw [← mul_assoc, ← map_mul]
  convert this using 3
  have P0 : ∏ j, h j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => aux_sym_10434.tb.1.ne_zero j
  refine Subtype.ext (show a * (u i ^ (m + 1) * g) = a * g * ((∏ j, h j) / aux_sym_7980 D h) ^ (m + 1) * (r : L) ^ (m + 1) from ?_)
  rw [aux_sym_5656, mul_assoc _ _ (_ ^ _), ← mul_pow, mul_left_comm _ (u i), div_mul_div_cancel₀ aux_sym_9461, div_self P0]
  ring

end AuxNs2186.AuxNs2926.C
