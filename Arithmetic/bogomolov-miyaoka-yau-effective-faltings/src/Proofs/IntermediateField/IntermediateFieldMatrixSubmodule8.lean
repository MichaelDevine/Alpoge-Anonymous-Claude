import Proofs.IntermediateField.IntermediateFieldDerivationFinrankNe
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem aux_lem_17219 : auxDef_13507 := by
  intro ad h_step_53197 aux_sym_7413 aux_sym_6979 L Ω F _ _ _ _ _ _ t hB hg C s N w M r b Q f hb hw hf hQ aux_sym_2060 hA ψ hψ
  have aux_sym_2765 := ad.mean L Ω t hB
  obtain ⟨d1, d2, -⟩ := (ad.degree L Ω t hB F F F).basis (C.ν w) r f (aux_sym_2060.2 ▸ hA) aux_sym_2060.1
  have key : ψ = (-1 : ℝ) • fun β : aux_sym_3292 L t => aux_sym_6360 (aux_sym_10069 Ω (C.ν w β) f) := by
    funext β
    obtain ⟨r', e, he, hon⟩ := hA.1 β
    obtain rfl : r' = r := by
      rw [← AuxNs420.finrank_eq_lem hon he, ← aux_sym_2060.2, finrank_span_eq_card aux_sym_2060.1, Fintype.card_fin]
    have hmem (i) : e i ∈ C.X.R w 0 := he ▸ Submodule.subset_span ⟨i, rfl⟩
    choose g hg' using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp (he ▸ AuxNs146.aux_sym_208 aux_sym_2060 i)
    have := hB.char
    have hu : aux_sym_7835 β.1 (N.factorial : Ω) = 1 := by
      have := β.2.1 (N.factorial : L) (Nat.cast_ne_zero.mpr N.factorial_ne_zero)
      rw [map_natCast] at this
      simp [eq_of_valuation_nnreal_lem_22, this]
    obtain ⟨-, p2, aux_sym_838⟩ := aux_sym_6979 Ω F C.X s b hb N w M Q r' e hw hf hQ hmem
    obtain ⟨aux_sym_838, aux_sym_2364⟩ := aux_sym_838 (aux_sym_7835 β.1)
    have h1 : detISupProdDef (aux_sym_7835 β.1) (aux_sym_5600 Q e) (wt (aux_sym_7835 β.1) b (fun j => (Q j).val C.X.x) w) = 1 := by
      refine ((aux_sym_7413.aux_sym_3781 Ω _ r' (aux_sym_7835 β.1) _ _ (of_valuation_nnreal_lem_2 _) fun j => (aux_sym_838 j).imp fun _ h => h.2).2 fun a => ?_).1
      rw [← aux_sym_2364 (of_valuation_nnreal_lem_2 _) hu a, eq_of_valuation_nnreal_lem_22, h_step_53197 L Ω F t hB C.X β hg s b hb w hw _
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i))]
      have := hon a
      rw [AuxNs409.ν] at this
      rw [this, Finset.sup_univ_eq_ciSup, NNReal.coe_iSup]
    have h2 : f = fun i => ∑ j, Matrix.of g i j • e j := funext fun i => (hg' i).symm
    have h3 := ((aux_sym_7413.aux_sym_6674 Ω _ r' (aux_sym_5600 Q e)).2 (aux_sym_7835 β.1) (wt (aux_sym_7835 β.1) b (fun j => (Q j).val C.X.x) w) fun j => by
      obtain ⟨c, -, hc⟩ := aux_sym_838 j
      rw [hc]
      exact (aux_sym_7835 β.1).nonneg c).1 (Matrix.of g)
    rw [hψ, Pi.smul_apply, h2, (p2 r' _).1, h3, h1, (ad.norm Ω F F β.1).aux_sym_3275 _ r' e _ hon]
    simp [aux_sym_6360, eq_of_valuation_nnreal_lem_22]
  rw [key, aux_sym_2765.fld_1035.smul _ _ d1, ← d2, aux_sym_2060.2]
  exact ⟨aux_sym_2765.map₂ (fun a _ => -1 * a) _ _ (by simp) d1 d1, by ring⟩

end aux_sym_5167.AuxNs6225.AuxStruct29
