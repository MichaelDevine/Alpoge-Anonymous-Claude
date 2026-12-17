import Proofs.General.AuxDefs38

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs6772

variable {M : AuxNs400} {Γ : aux_sym_2892 M}

theorem aux_sym_1757 {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} (hA : aux_decl_578 Γ Q A) {x : M.K}
    (hx : x ∈ A) : x ∈ Γ.V :=
  hA.le hx

theorem aux_mem_lem_461 {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} (hA : aux_decl_578 Γ Q A) (x : Γ.V)
    (hx : x.1 ∈ A) : Γ.ρ x ∈ Q := by
  have : Γ.ρ x ∈ (Q : Set Γ.L) := by rw [← hA.image]; exact ⟨x, hx, rfl⟩
  exact this

theorem lt_of_subalgebra_lem_5 {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} {W : ValuationSubring M.K}
    (hA : aux_decl_578 Γ Q A) (hW : AuxNs4911 W (A : Set M.K)) (x : Γ.V) (hx : x.1 ∈ A)
    (hq : Q.valuation (Γ.ρ x) < 1) : W.valuation x.1 < 1 := by
  rcases lt_or_eq_of_le ((W.valuation_le_one_iff x.1).2 (hW.1 hx)) with h | h
  · exact h
  · exfalso
    have hx0 : x.1 ≠ 0 := by rintro h0; rw [h0, map_zero] at h; exact zero_ne_one h
    have hinv : x.1⁻¹ ∈ A := hW.2 x.1 hx h
    have hxV : x.1⁻¹ ∈ Γ.V := aux_sym_1757 hA hinv
    have h1 : Γ.ρ x * Γ.ρ ⟨x.1⁻¹, hxV⟩ = 1 := by
      rw [← map_mul]
      have : x * ⟨x.1⁻¹, hxV⟩ = 1 := Subtype.ext (by simp [hx0])
      rw [this, map_one]
    have hmem : Γ.ρ ⟨x.1⁻¹, hxV⟩ ∈ Q := aux_mem_lem_461 hA ⟨x.1⁻¹, hxV⟩ hinv
    have h2 := (Q.valuation_le_one_iff _).2 hmem
    have h3 := congrArg Q.valuation h1
    rw [map_mul, map_one] at h3
    have : Q.valuation (Γ.ρ x) * Q.valuation (Γ.ρ ⟨x.1⁻¹, hxV⟩) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' h2) hq
    rw [h3] at this
    exact lt_irrefl _ this

theorem lt_of_subalgebra_lem {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} {W : ValuationSubring M.K}
    (hA : aux_decl_578 Γ Q A) (hW : AuxNs4911 W (A : Set M.K)) (x : Γ.V) (hx : x.1 ∈ A)
    (hw : W.valuation x.1 < 1) : Q.valuation (Γ.ρ x) < 1 := by
  have hmem : Γ.ρ x ∈ Q := aux_mem_lem_461 hA x hx
  rcases lt_or_eq_of_le ((Q.valuation_le_one_iff _).2 hmem) with h | h
  · exact h
  · exfalso
    have hx0 : x.1 ≠ 0 := by
      intro h0
      have : x = 0 := Subtype.ext h0
      rw [this, map_zero, map_zero] at h; exact zero_ne_one h
    have hinv := hA.unit x hx h
    have aux_sym_6200 : W.valuation x.1⁻¹ ≤ 1 := (W.valuation_le_one_iff _).2 (hW.1 hinv)
    have h3 : W.valuation x.1 * W.valuation x.1⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    have : W.valuation x.1 * W.valuation x.1⁻¹ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' aux_sym_6200) hw
    rw [h3] at this
    exact lt_irrefl _ this

theorem aux_lem_17668 (aux_sym_3597 : AuxStruct230) {Q : ValuationSubring Γ.L} {A A' : Subalgebra M.O M.K}
    (hA : aux_decl_578 Γ Q A) (hA' : aux_decl_578 Γ Q A') : A = A' := by
  obtain ⟨-, aux_sym_5737, -, h_step_30850⟩ := aux_sym_3597.aux_sym_6663 M.K Γ.L Γ.V Γ.ρ Q Γ.aux_sym_1139
  have dom : ∀ A : Subalgebra M.O M.K, aux_decl_578 Γ Q A → AuxNs4911 aux_sym_5737 (A : Set M.K) := by
    intro A hA
    refine ⟨fun x hx => ?_, fun x hx h => ?_⟩
    · exact (h_step_30850 ⟨x, aux_sym_1757 hA hx⟩).1.2 (aux_mem_lem_461 hA ⟨x, aux_sym_1757 hA hx⟩ hx)
    · exact hA.unit ⟨x, aux_sym_1757 hA hx⟩ hx ((h_step_30850 ⟨x, aux_sym_1757 hA hx⟩).2.1 h)
  exact (aux_sym_3597.aux_sym_6669 M Γ Γ Q Q A A' hA hA').1 aux_sym_5737 (dom A hA) (dom A' hA')

end AuxNs6772

theorem AuxNs6772 : auxDef_10639 := by
  classical
  intro aux_sym_3597 h_step_48981 h_step_41943 h_step_13802 M Γ P₀ T B hO y hy
  have h_step_32598 : AuxNs5212 M.aux_sym_10633 T := fun c hc => by
    obtain ⟨J, aux_sym_5952, hu⟩ := hO.aux_sym_939 c hc
    exact ⟨J, fun f hf P hP => aux_sym_5952 f hf P (Set.mem_insert_of_mem _ hP), hu⟩
  have h_step_12597 : ∀ P ∈ T, Over M.F P ∧ P ≠ ⊤ := fun P hP =>
    hO.place P (Set.mem_insert_of_mem _ hP)
  have h_step_43780 : ∀ P ∈ T, P ≠ P₀ := fun P hP h => hO.off (h ▸ hP)
  obtain ⟨e, heB, h_step_54643, h_step_36868⟩ :
      ∃ e ∈ B, (∀ P ∈ T, P.valuation e < 1) ∧ Γ.V.valuation e = 1 := by
    set D := Algebra.adjoin M.F (B : Set M.K) with h_step_7547
    have hD := hO.aux_sym_7162
    have := hD.fraction
    have h_step_42762 : ∀ P : ValuationSubring M.K, P ≠ P₀ → Over M.F P → ∀ x ∈ D, x ∈ P := by
      intro P hP hF x hx
      let S : Subalgebra M.F M.K := { P.toSubring with algebraMap_mem' := hF }
      have hle : D ≤ S := Algebra.adjoin_le (fun f hf => ((hO.mem f).1 hf).2 P hP hF)
      exact hle hx
    have hd : ∀ P ∈ T, ∃ d ∈ D, d ≠ 0 ∧ P.valuation d < 1 := by
      intro P hP
      obtain ⟨hF, aux_sym_8036⟩ := h_step_12597 P hP
      obtain ⟨x, hx⟩ : ∃ x, x ∉ P := by
        by_contra hc; exact aux_sym_8036 (eq_top_iff.2 fun x _ => not_not.1 fun h => hc ⟨x, h⟩)
      obtain ⟨d1, d2, aux_sym_5488, hxd⟩ := IsFractionRing.div_surjective (A := D) x
      have e1 : algebraMap D M.K d1 = (d1 : M.K) := rfl
      have e2 : algebraMap D M.K d2 = (d2 : M.K) := rfl
      rw [e1, e2] at hxd
      have h_step_19546 : (d2 : M.K) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero aux_sym_5488 (Subtype.ext h0)
      refine ⟨d2, d2.2, h_step_19546, ?_⟩
      by_contra aux_sym_1561
      have h1 : P.valuation (d2 : M.K) = 1 :=
        le_antisymm ((P.valuation_le_one_iff _).2 (h_step_42762 P (h_step_43780 P hP) hF _ d2.2)) (not_lt.1 aux_sym_1561)
      have h2 : P.valuation (d1 : M.K) ≤ 1 :=
        (P.valuation_le_one_iff _).2 (h_step_42762 P (h_step_43780 P hP) hF _ d1.2)
      have h3 : (d1 : M.K) = x * d2 := by rw [← hxd]; field_simp
      rw [h3, map_mul, h1, mul_one] at h2
      exact hx ((P.valuation_le_one_iff _).1 h2)
    choose! d h_step_45764 aux_sym_6653 h_step_37899 using hd
    have hT := hO.finite
    set e0 := ∏ P ∈ hT.toFinset, d P with he0
    have h_step_187 : e0 ∈ D := Subalgebra.prod_mem _ fun P hP => h_step_45764 P (hT.mem_toFinset.1 hP)
    have h_step_20478 : e0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun P hP => aux_sym_6653 P (hT.mem_toFinset.1 hP)
    have h_step_33064 : ∀ P ∈ T, P.valuation e0 < 1 := by
      intro P hP
      rw [he0, map_prod, ← Finset.mul_prod_erase _ _ (hT.mem_toFinset.2 hP)]
      refine lt_of_le_of_lt (mul_le_of_le_one_right' (Finset.prod_le_one fun P' hP' => ?_))
        (h_step_37899 P hP)
      exact (P.valuation_le_one_iff _).2 (h_step_42762 P (h_step_43780 P hP) (h_step_12597 P hP).1 _
        (h_step_45764 P' (hT.mem_toFinset.1 (Finset.mem_of_mem_erase hP'))))
    obtain ⟨-, -, hgen, -⟩ := aux_sym_3597.aux_sym_9035 M Γ
    obtain ⟨a, ha⟩ := hgen e0
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero] at ha
      exact h_step_20478 ((Valuation.zero_iff _).1 ha)
    have aux_sym_1515 : Γ.V.valuation (algebraMap M.F M.K a⁻¹ * e0) = 1 := by
      rw [map_mul, ha, map_inv₀, map_inv₀, inv_mul_cancel₀]
      rw [Ne, Valuation.zero_iff, map_eq_zero]
      exact ha0
    refine ⟨algebraMap M.F M.K a⁻¹ * e0, ?_, fun P hP => ?_, aux_sym_1515⟩
    · refine (hO.mem _).2 ⟨(Γ.V.valuation_le_one_iff _).1 aux_sym_1515.le, fun P hP hF => ?_⟩
      exact mul_mem (hF a⁻¹) (h_step_42762 P hP hF e0 h_step_187)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.valuation_le_one_iff _).2
        ((h_step_12597 P hP).1 a⁻¹))) (h_step_33064 P hP)
  have h_step_36545 : e ∈ Γ.V := (Γ.V.valuation_le_one_iff e).1 h_step_36868.le
  set aux_sym_10544 : Γ.V := ⟨e, h_step_36545⟩ with h_step_1287
  have h_step_10896 : Γ.ρ aux_sym_10544 ≠ 0 := by
    obtain ⟨h0, -⟩ := aux_sym_3597.aux_sym_6663 M.K Γ.L Γ.V Γ.ρ ⊤ Γ.aux_sym_1139
    intro h; have := (h0 aux_sym_10544).1 h; rw [show aux_sym_10544.1 = e from rfl, h_step_36868] at this
    exact lt_irrefl _ this
  obtain ⟨B', h_step_55090, hB'⟩ := hO.fibre
  have h_step_21187 : IsDedekindDomain B'.toSubring := hB'.fld_1644
  have h_step_14418 : IsFractionRing B'.toSubring Γ.L := hB'.fraction
  have h_step_37534 : ∀ z, z ∈ B'.toSubring ↔ ∃ g : Γ.V, g.1 ∈ B ∧ Γ.ρ g = z := by
    intro z
    change z ∈ (B' : Set Γ.L) ↔ _
    rw [h_step_55090]; rfl
  have h_step_29768 : Γ.ρ aux_sym_10544 ∈ B'.toSubring := (h_step_37534 _).2 ⟨aux_sym_10544, heB, rfl⟩
  let R : ValuationSubring Γ.L → Γ.V → Prop := fun Q a => ∃ P ∈ T, ∃ A : Subalgebra M.O M.K,
    aux_decl_578 Γ Q A ∧ a.1 ∈ A ∧ (A : Set M.K) ⊆ P ∧ P.valuation (y - a.1) < 1
  let tgt : ValuationSubring Γ.L → Γ.L := fun Q =>
    if hQ : ∃ a, R Q a then Γ.ρ hQ.choose else 0
  have h_step_431 : ∀ Q, tgt Q ∈ Q := by
    intro Q
    by_cases hQ : ∃ a, R Q a
    · have e1 : tgt Q = Γ.ρ hQ.choose := dite_eq_left hQ
      obtain ⟨P, -, A, hA, ha, -⟩ := hQ.choose_spec
      rw [e1]; exact AuxNs6772.aux_mem_lem_461 hA _ ha
    · have e1 : tgt Q = 0 := dite_eq_right hQ
      rw [e1]; exact Q.zero_mem
  have hfin := ((aux_sym_3597.aux_sym_4512 Γ.L B'.toSubring h_step_21187 h_step_14418).2.1 (Γ.ρ aux_sym_10544)⁻¹)
  obtain ⟨f, hf1, hf2⟩ := aux_sym_3597.aux_sym_7070 Γ.L B'.toSubring h_step_21187 h_step_14418 hfin.toFinset tgt (Γ.ρ aux_sym_10544)⁻¹
    (fun Q hQ => ((hfin.mem_toFinset).1 hQ).1)
  have h_step_46411 : f ∈ B'.toSubring := by
    refine (aux_sym_3597.aux_sym_4512 Γ.L B'.toSubring h_step_21187 h_step_14418).1 B'.toSubring le_rfl f (fun Q hQ => ?_)
    by_cases hS : Q ∈ hfin.toFinset
    · have h1 := hf1 Q hS
      have h2 : Γ.ρ aux_sym_10544 ∈ Q := hQ h_step_29768
      have : f = Γ.ρ aux_sym_10544 * ((Γ.ρ aux_sym_10544)⁻¹ * (f - tgt Q)) + tgt Q := by
        field_simp
        ring
      rw [this]
      exact add_mem (mul_mem h2 h1) (h_step_431 Q)
    · exact hf2 Q hS hQ
  obtain ⟨g, hgB, hgf⟩ := (h_step_37534 f).1 h_step_46411
  refine ⟨g.1, hgB, fun P hP W h_step_18222 h_step_16388 => ?_⟩
  have h_step_43828 : ∀ z, P.valuation z < 1 → W.valuation z < 1 := fun z hz =>
    (W.mem_nonunits_iff).1
      (ValuationSubring.nonunits_le_nonunits.2 h_step_18222 ((P.mem_nonunits_iff).2 hz))
  obtain ⟨Q, A, hA, h_step_40153⟩ := h_step_48981 M Γ W h_step_16388
  obtain ⟨-, h_step_32136⟩ := h_step_13802 M Γ P₀ T B hO P hP W h_step_18222 h_step_16388
  obtain ⟨hBA, hyA⟩ := h_step_32136 Q A hA h_step_40153
  obtain ⟨a, h_step_43564, ha⟩ := (hyA y).1 (hy P hP W h_step_18222 h_step_16388)
  have h_step_14678 : (A : Set M.K) ⊆ P := fun x hx => h_step_18222 (h_step_40153.1 hx)
  have hex : ∃ a, R Q a := ⟨⟨a, AuxNs6772.aux_sym_1757 hA h_step_43564⟩, P, hP, A, hA, h_step_43564, h_step_14678, ha⟩
  obtain ⟨P', hP', A', hA', h_step_50740, h_step_30928, ha'⟩ := hex.choose_spec
  have h_step_41257 : A' = A := AuxNs6772.aux_lem_17668 aux_sym_3597 hA' hA
  subst h_step_41257
  have h_step_40482 : P' = P := (h_step_41943 M Γ Q A' T hA h_step_32598 h_step_12597 P hP h_step_14678).1 P' hP' h_step_30928
  subst h_step_40482
  set a' := hex.choose with h_step_10003
  have h_step_19783 : tgt Q = Γ.ρ a' := dite_eq_left hex
  have h_step_35007 : Q.valuation (Γ.ρ aux_sym_10544) < 1 :=
    AuxNs6772.lt_of_subalgebra_lem hA h_step_40153 aux_sym_10544 (hBA heB) (h_step_43828 e (h_step_54643 P' hP'))
  have h_step_22712 : Q ∈ hfin.toFinset := by
    rw [hfin.mem_toFinset]
    refine ⟨fun z hz => ?_, fun aux_sym_7472 => ?_⟩
    · obtain ⟨g', h_step_44813, rfl⟩ := (h_step_37534 z).1 hz
      exact AuxNs6772.aux_mem_lem_461 hA g' (hBA h_step_44813)
    · have h3 : Q.valuation (Γ.ρ aux_sym_10544) * Q.valuation (Γ.ρ aux_sym_10544)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ h_step_10896, map_one]
      have : Q.valuation (Γ.ρ aux_sym_10544) * Q.valuation (Γ.ρ aux_sym_10544)⁻¹ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_right' ((Q.valuation_le_one_iff _).2 aux_sym_7472)) h_step_35007
      rw [h3] at this
      exact lt_irrefl _ this
  have h1 := hf1 Q h_step_22712
  rw [h_step_19783] at h1
  have aux_sym_8343 : Q.valuation (Γ.ρ (a' - g)) < 1 := by
    have : Γ.ρ (a' - g) = -(Γ.ρ aux_sym_10544 * ((Γ.ρ aux_sym_10544)⁻¹ * (f - Γ.ρ a'))) := by
      rw [map_sub, hgf]; field_simp; ring
    rw [this, Valuation.map_neg, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((Q.valuation_le_one_iff _).2 h1)) h_step_35007
  have h_step_11608 : (a' - g).1 ∈ A' := by
    have : (a' - g).1 = a'.1 - g.1 := rfl
    rw [this]; exact A'.sub_mem h_step_50740 (hBA hgB)
  have aux_sym_6200 := AuxNs6772.lt_of_subalgebra_lem_5 hA h_step_40153 (a' - g) h_step_11608 aux_sym_8343
  have aux_sym_4620 := h_step_43828 _ ha'
  have : y - g.1 = (y - a'.1) + (a' - g).1 := by
    have : (a' - g).1 = a'.1 - g.1 := rfl
    rw [this]; ring
  rw [this]
  exact Valuation.map_add_lt _ aux_sym_4620 aux_sym_6200

end aux_sym_5167.AuxNs2369
