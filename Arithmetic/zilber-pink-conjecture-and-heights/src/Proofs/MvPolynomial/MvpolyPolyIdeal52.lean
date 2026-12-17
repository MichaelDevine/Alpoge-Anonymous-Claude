import Proofs.Polynomial.PolyIdealRingHomMem
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000.AuxNs2729
open MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.AuxNs64 aux_sym_6671.AuxNs462.T
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext

theorem aux_sym_331 (ge : aux_sym_8992) (aux_sym_5344 : auxDef_502) (aux_sym_6682 : auxDef_6731) (aux_sym_9412 : auxDef_3965) : coeffDef_22 := by
  intro T m V p G Δ x I τ K k H
  have key : ∀ F ∈ m.A V ⊤, AuxNs6466 V Δ x F → ∀ η ∈ Δ, ∀ t : ℂˣ, V.valuation t.1 = 1 → ∀ τ', auxDef_1495 m V (t • η • x) I τ' →
      ∀ b, V.valuation (coeff (.single b 1) (τ' F)) < 1 := fun F a h η u t v τ' k' b => by
    have v' : V.valuation t⁻¹.1 = 1 := by rw [Units.val_inv_eq_inv_val, map_inv₀, v, inv_one]
    obtain ⟨σ, s1, s2⟩ := aux_sym_5205 k'.2.2.1
    rw [← eval_eq_lem_118 F, Polynomial.eval_eq_sum_range, map_sum, map_sum]
    refine V.valuation.map_sum_lt one_ne_zero fun j _ => ?_
    have h' : AuxNs6466 V Δ x ((T.aux_sym_9676 F).coeff j) := fun g o s r => by
      have := aux_sym_112 (V := V) (P := (T.aux_sym_9676 F).map (T.ev (s • g • x) : T.R →+* ℂ)) (fun j => by
        rw [Polynomial.coeff_map]; exact m.aux_mem_lem_930 (aux_sym_1032 K k.1 o r).1 _ (m.coeff_mem_lem_2 a j)) (fun s' r' => by
        rw [Polynomial.eval_map, ring_hom_complex_eq_lem_5, ← mul_smul]; exact h g o _ (by rw [Units.val_mul, map_mul, r, r', one_mul])) j
      rwa [Polynomial.coeff_map] at this
    have := (aux_sym_192 aux_sym_6682 G k (σ.comp (T.ρ η : T.R →ₐ[aux_sym_4014] T.R)) (fun f => (s1 _).trans (T.aux_sym_2867 ..)) (fun b => (s2 1 _ (aux_lem_8148 (m.aux_sym_7014 _))).symm ▸
      (coeff_iff_of_subring_lem (S := V.toSubring)).1 (mul_mem (coeff_iff_of_subring_lem.2 ((K η u).2 _ _ _ k' _)) (mem_of_subring_lem_17 (pow_mem ((V.valuation_le_one_iff _).1 v'.le) _))))
      _).2 (H j _ (((K _ (inv_mem u)).1.1 _).2 (m.aux_le_lem_1756 bot_le (m.coeff_mem_lem_2 a j))) (aux_lem_8148 (coeff_lem_24 F j)) (fun y I τ c =>
        of_alg_hom_complex_lem_10 (τ.comp (T.ρ η⁻¹ : T.R →ₐ[aux_sym_4014] T.R)) ((K _ (inv_mem u)).2 y I τ c) (m.coeff_mem_lem_2 a j)) (aux_lem_11393 h' (inv_mem u))) b
    change V.valuation (coeff _ (σ (T.ρ η _))) < 1 at this
    rwa [aux_eq_lem_28, s2 j _ (coeff_lem_24 F j), coeff_mul_C, map_mul, map_pow, v', one_pow, mul_one, ← mul_one ((T.aux_sym_9676 F).coeff j),
      ← one_pow j (M := T.R)] at this
  obtain ⟨c, hc, u⟩ := k.2.1
  obtain ⟨Θ, hΘ⟩ := aux_sym_5344 T m V p G c hc I fun e => by simp [e] at u
  let S := {s : Δ × ℂˣ // V.valuation s.2.1 = 1 ∧ V.valuation (T.ev (s.2 • s.1.1 • x) (aux_sym_260 m c I)) = 1}
  choose P p1 p2 aux_sym_838 using fun s : S => aux_sym_5619 (aux_sym_1032 K k.1 s.1.1.2 s.2.1)
  obtain ⟨L, _, χ, c1, c2⟩ := aux_lem_15671 G.1 (fun b => aux_sym_5491 m V (I b)) (I := ⨅ s, P s) (Ideal.mem_iInf.2 fun s => (aux_sym_838 s _).2 (by
      obtain ⟨_, _, _, _, -, g⟩ := G
      simpa using g.aux_sym_4978.1))
    (ne_top_of_le_ne_top (p1 ⟨(1, 1), by simp, by simpa using u⟩).ne_top (iInf_le _ _))
    (fun a h => Ideal.mem_iInf.2 fun s => (p1 s).mem_of_pow_mem _ (Ideal.mem_iInf.1 h s)) fun i Q h => Ideal.mem_iInf.2 fun s => by
      obtain ⟨τ', t, -⟩ := hΘ.ev (s.1.2 • s.1.1.1 • x) fun e => by simpa [e] using s.2.2
      have k' : auxDef_1495 m V _ I τ' := ⟨aux_sym_1032 K k.1 s.1.1.2 s.2.1, ⟨c, hc, s.2.2⟩, t⟩
      have := key _ (mul_mem (aux_mem_lem_598 G c I) (MvPolynomial.aeval (fun b => aux_sym_5491 m V (I b)) Q).2) (fun g o s r => by
        have a := m.aux_mem_lem_930 (aux_sym_1032 K k.1 o r).1 _ (aux_mem_lem_598 G c I)
        rw [map_mul]
        by_cases e : V.valuation (T.ev (s • g • x) (aux_sym_260 m c I)) < 1
        · exact aux_lem_11712 V e (m.aux_mem_lem_930 (aux_sym_1032 K k.1 o r).1 _ (Subtype.prop _))
        · exact aux_lem_23662 V a ((aux_sym_838 ⟨(⟨g, o⟩, s), r, (aux_iff_lem_1376 V a).2 e⟩ _).1 (Ideal.mem_iInf.1 h _))) _ s.1.1.2 _ s.2.1 τ' k' i
      rw [map_mul, aux_lem_8164, t.1, t.1] at this
      have := V.valuation.map_sub_lt this (aux_lem_23662 V (((aux_sym_9412 T m V p G _).2 I τ' k' ⟨_, aux_mem_lem_598 G c I⟩).1 (.single i 1))
        ((aux_sym_838 s _).1 (Ideal.mem_iInf.1 h s)))
      rw [add_sub_cancel_right, map_mul, s.2.2, one_mul] at this
      refine (aux_sym_838 s _).2 ((congrArg _ ?_).trans_lt this)
      rw [← t.1]
      exact (mvpoly_coeff_of_ring_hom_lem_2 ((τ' : T.R →+* AuxNs30 T ℂ).comp (m.A V ⊤).subtype) (y := fun b => aux_sym_5491 m V (I b)) t.2 i Q).symm
  exact fun a h => ge T m V p G L χ _ I (fun _ => rfl) (fun a h => c1 a (le_iInf p2 h)) c2 a
    (c1 a (Ideal.mem_iInf.2 fun s => (aux_sym_838 s _).2 (h _ s.1.1.2 _ s.2.1)))

end aux_sym_6671.aux_sym_3000.AuxNs2729
