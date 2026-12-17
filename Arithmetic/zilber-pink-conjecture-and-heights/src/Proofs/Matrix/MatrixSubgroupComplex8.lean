import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly169

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000
open Matrix MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_10349 AuxNs104 finrankDef_2 aux_sym_6058 aux_sym_3395 aux_decl_38 aux_sym_79 aux_sym_326 auxDef_501 auxDef_8790 AuxStruct76 aux_sym_5458 aux_sym_5701 aux_sym_3254 AuxNs4222 AuxNs5212 aux_sym_9369 AuxNs235 auxDef_9 CoprimeStruct2)

theorem of_complex_lem_71 {P Q : ℕ → ValuationSubring ℂ → Prop} (hP : aux_sym_3372 P) (hQ : aux_sym_3372 Q) :
    aux_sym_3372 fun p V => P p V ∧ Q p V := by
  obtain ⟨N, hN, h⟩ := hP
  obtain ⟨N', hN', h'⟩ := hQ
  exact ⟨N * N', Nat.mul_pos hN hN', fun p hp hd V hV =>
    ⟨h p hp (fun d => hd (Dvd.dvd.mul_right d _)) V hV, h' p hp (fun d => hd (Dvd.dvd.mul_left d _)) V hV⟩⟩

theorem aux_lem_21837 {P Q : ∀ p, aux_sym_360 p → Prop} (hP : aux_sym_1633 P) (h : ∀ p v, P p v → Q p v) : aux_sym_1633 Q := by
  obtain ⟨N, hN, hP⟩ := hP
  exact ⟨N, hN, fun p hp hd V hV hV' => h p _ (hP p hp hd V hV hV')⟩

theorem aux_lem_26120 {P Q : ∀ p, aux_sym_360 p → Prop} (hP : aux_sym_1633 P) (hQ : aux_sym_1633 Q) : aux_sym_1633 fun p v => P p v ∧ Q p v := by
  obtain ⟨N, hN, h⟩ := of_complex_lem_71 hP hQ
  exact ⟨N, hN, fun p hp hd V hV hV' => ⟨(h p hp hd V hV).1 hV', (h p hp hd V hV).2 hV'⟩⟩

theorem of_complex_lem_158 {K K' : aux_sym_6424} (hle : K ≤ K') {V : ValuationSubring ℂ} {p : ℕ} (h : AuxNs4126 K' V p) : AuxNs4126 K V p :=
  fun a ha => h a (hle ha)

theorem aux_lem_4802 {P Q : ∀ p, aux_sym_360 p → Prop} (hP : aux_sym_298 P) (hQ : aux_sym_298 Q) : aux_sym_298 fun p v => P p v ∧ Q p v := by
  obtain ⟨K, hK, hP⟩ := hP
  obtain ⟨K', hK', hQ⟩ := hQ
  haveI := hK
  haveI := hK'
  refine ⟨K ⊔ K', inferInstance, aux_lem_21837 (aux_lem_26120 hP hQ) fun p v h hs => ⟨h.1 ?_, h.2 ?_⟩⟩
  · exact of_complex_lem_158 le_sup_left hs
  · exact of_complex_lem_158 le_sup_right hs

theorem aux_lem_13359 {P Q R : ∀ p, aux_sym_360 p → Prop} (hP : aux_sym_298 P) (hQ : aux_sym_1633 Q) (h : ∀ p v, P p v → Q p v → R p v) : aux_sym_298 R := by
  obtain ⟨K, hK, hP⟩ := hP
  exact ⟨K, hK, aux_lem_21837 (aux_lem_26120 hP hQ) fun p v h' hs => h p v (h'.1 hs) h'.2⟩

theorem aux_lem_2038 : auxDef_2887 := by
  intro h_step_26386 h_step_29612 hRA h_step_43713 h_step_50311 h_step_1052 h_step_25300 h_step_18731 h_step_10165 h_step_48327 h_step_4336 h_step_36410
  intro S hS D c 𝔱 M T o m aux_sym_9862 hM h3 hIs
  have aux_sym_6448 : AuxNs3567 (S.C D) c 𝔱 := h_step_4336 D (S.C D) c 𝔱 ⟨S⟩ aux_sym_9862
  obtain ⟨r, -, hr, hrM, h_step_6393⟩ := h_step_25300.2 _ (h_step_36410 S hS D c 𝔱 M T o m aux_sym_9862 hM h3 hIs) M hM
  have h_step_31707 := h_step_50311 D (S.C D) M T o m hM h3 hIs c 𝔱 r aux_sym_9862 aux_sym_6448 hr hrM h_step_6393
  have h_step_35176 := (h_step_18731 D c 𝔱 aux_sym_9862).1
  obtain ⟨x, hxc, hxQ⟩ := (h_step_1052 D (S.C D) M T o m hM h3 hIs).1 c h_step_35176
  have h_step_26073 : aux_sym_1633 fun p v => m.aux_sym_3628 v.V x := by
    obtain ⟨N, hN, h⟩ := (h_step_26386 T m m).2 x hxQ
    exact ⟨N, hN, fun p hp hd V hV _ => h p hp hd V hV⟩
  have h_step_54099 := h_step_43713 D c 𝔱 3 aux_sym_9862 (by norm_num)
  have h_step_10688 := (h_step_10165 D c 𝔱 aux_sym_9862).1
  have hG := (h_step_1052 D (S.C D) M T o m hM h3 hIs).2
  have hL := h_step_48327 D (S.C D) M T o m hM h3 hIs
  have aux_sym_7299 := hL.2.2 c 𝔱 aux_sym_9862
  refine aux_lem_13359 (aux_lem_4802 h_step_31707 h_step_54099)
    (aux_lem_26120 hG (aux_lem_26120 hL.2.1 (aux_lem_26120 aux_sym_7299 h_step_26073))) ?_
  rintro p v ⟨hb, ht⟩ ⟨hgd, aux_sym_7560, h_step_27671, aux_sym_2202⟩ N j A hN hA
  obtain ⟨δ', aux_sym_5513⟩ := ht _ h_step_10688
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := aux_sym_5513.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (h_step_29612 T m v.V p hgd.1 x).1 aux_sym_2202
  obtain ⟨s, Φ, h_step_46061, -⟩ := hb δ x I τ aux_sym_5513 hxc hxQ hτ
  obtain ⟨A', hA', h_step_55136, -⟩ := aux_sym_7560 N j hN
  have h_step_41257 : A = A' := Subgroup.ext fun g => (hA g).trans (hA' g).symm
  subst h_step_41257
  exact hRA T m v.V p hgd.1 s δ Φ x I τ A h_step_46061 h_step_55136 (h_step_27671 N j A δ hN hA aux_sym_5513)

end aux_sym_6671.aux_sym_3000
