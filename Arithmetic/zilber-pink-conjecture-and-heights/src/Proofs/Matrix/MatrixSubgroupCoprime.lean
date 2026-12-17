import Mathlib
import Proofs.General.AuxLemmas1668

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv AuxNs104 aux_sym_6058 aux_sym_3395 aux_sym_79 auxDef_8790)

theorem of_complex_lem_191 {P Q : ℕ → ValuationSubring ℂ → Prop} (hP : aux_sym_3372 P) (hQ : aux_sym_3372 Q) :
    aux_sym_3372 fun p V => P p V ∧ Q p V := by
  obtain ⟨N, hN, h⟩ := hP
  obtain ⟨N', hN', h'⟩ := hQ
  exact ⟨N * N', Nat.mul_pos hN hN', fun p hp hd V hV =>
    ⟨h p hp (fun d => hd (Dvd.dvd.mul_right d _)) V hV, h' p hp (fun d => hd (Dvd.dvd.mul_left d _)) V hV⟩⟩

theorem aux_lem_28592 {P Q : ∀ p, aux_sym_360 p → Prop} (hP : aux_sym_1633 P) (h : ∀ p v, P p v → Q p v) : aux_sym_1633 Q := by
  obtain ⟨N, hN, hP⟩ := hP
  exact ⟨N, hN, fun p hp hd V hV hV' => h p _ (hP p hp hd V hV hV')⟩

theorem aux_lem_23405 {P Q : ∀ p, aux_sym_360 p → Prop} (hP : aux_sym_1633 P) (hQ : aux_sym_1633 Q) : aux_sym_1633 fun p v => P p v ∧ Q p v := by
  obtain ⟨N, hN, h⟩ := of_complex_lem_191 hP hQ
  exact ⟨N, hN, fun p hp hd V hV hV' => ⟨(h p hp hd V hV).1 hV', (h p hp hd V hV).2 hV'⟩⟩

theorem aux_lem_21700 {P Q : ∀ p, aux_sym_360 p → Prop} (hP : aux_sym_298 P) (hQ : aux_sym_298 Q) : aux_sym_298 fun p v => P p v ∧ Q p v := by
  obtain ⟨K, hK, hP⟩ := hP
  obtain ⟨K', hK', hQ⟩ := hQ
  haveI := hK
  haveI := hK'
  refine ⟨K ⊔ K', inferInstance, aux_lem_28592 (aux_lem_23405 hP hQ) fun p v h hs => ⟨h.1 ?_, h.2 ?_⟩⟩
  · exact fun a ha => hs a (le_sup_left (a := K) ha)
  · exact fun a ha => hs a (le_sup_right (a := K) ha)

theorem aux_le_lem_834 {D : AuxStruct54} (a b : ℕ) : D.aux_sym_5807 (a * b) ≤ D.aux_sym_5807 b :=
  Subgroup.closure_mono fun γ hγ => ⟨hγ.1, fun i j => Dvd.dvd.trans ⟨(a : ℤ), by push_cast; ring⟩ (hγ.2 i j)⟩

theorem aux_lem_32993 {D : AuxStruct54} {d e : ℕ} {α : aux_sym_5046 D.n ℚ} (h : aux_sym_10430 D D d α) (he : 0 < e) : aux_sym_10430 D D (d * e) α := by
  obtain ⟨hd, hH, β, hβ, h1, h2, hden⟩ := h
  refine ⟨Nat.mul_pos hd he, hH, β, hβ, h1, h2, fun i j => ⟨?_, ?_⟩⟩
  · have hq := (Rat.den_eq_one_iff _).1 (hden i j).1
    rw [show ((d * e : ℕ) : ℚ) * α i j = ((e * ((d : ℚ) * α i j).num : ℤ) : ℚ) by push_cast; rw [hq]; ring]
    exact Rat.den_intCast _
  · have hq := (Rat.den_eq_one_iff _).1 (hden i j).2
    rw [show ((d * e : ℕ) : ℚ) * β j i = ((e * ((d : ℚ) * β j i).num : ℤ) : ℚ) by push_cast; rw [hq]; ring]
    exact Rat.den_intCast _

theorem of_complex_lem_662 {p : ℕ} {v : aux_sym_360 p} {D : AuxStruct54} {𝔱 : aux_sym_5898 D.n} {h : aux_sym_3583 D.n ℂ} {δ : aux_sym_5046 D.n ℚ} {m₀ : ℕ}
    (ht : AuxNs104 v 𝔱 (3 * m₀) h δ) : AuxNs104 v 𝔱 3 h δ := by
  obtain ⟨h1, h2, ⟨k, A, hA⟩, h4⟩ := ht
  refine ⟨h1, h2, ⟨k, (m₀ : ℤ) • A, ?_⟩, h4⟩
  rw [hA]
  ext a b
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  push_cast
  ring

theorem aux_lem_23298 {n r j : ℕ} {α : aux_sym_5046 n ℚ} (h : Eqv r 3 α 1) : Eqv (r ^ (j + 1)) 3 α 1 := by
  obtain ⟨k, B, hB⟩ := h
  refine ⟨k, (r : ℤ) ^ (j * k) • B, ?_⟩
  ext a b
  have h := congrFun (congrFun hB a) b
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul] at h ⊢
  push_cast at h ⊢
  rw [← pow_mul, show (j + 1) * k = j * k + k by ring, pow_add, mul_assoc, h]
  ring

theorem aux_lem_27650 : auxDef_875 := by
  intro h_step_26386 h_step_29612 h_step_21022 h_step_50311 h_step_1052 h_step_25300 h_step_18731 h_step_10165 h_step_48327 h_step_4336 h_step_29960 h_step_36410 h_step_37207 aux_sym_7630 S hS
  intro D 𝔱 T o m x aux_sym_9862 hIs hxQ m₀ hm₀
  have h0 : (0 : ℕ) < 3 := by norm_num
  have aux_sym_6448 : AuxNs3567 (S.C D) (o.pr x) 𝔱 := h_step_4336 D (S.C D) (o.pr x) 𝔱 ⟨S⟩ aux_sym_9862
  have h_step_37258 := aux_sym_7630 S hS D (o.pr x) 𝔱 aux_sym_9862 m₀ hm₀
  have h_step_21192 := h_step_36410 S hS D (o.pr x) 𝔱 3 T o m aux_sym_9862 h0 dvd_rfl hIs
  obtain ⟨r, -, hr, h_step_19499, h_step_34500, h_step_21353⟩ := h_step_25300.2 _ (aux_lem_21700 h_step_37258.2 h_step_21192) (3 * m₀) (by positivity)
  have hrM : ¬ r ∣ 3 := fun e => h_step_19499 (e.mul_right _)
  have h_step_31707 := h_step_50311 D (S.C D) 3 T o m h0 dvd_rfl hIs (o.pr x) 𝔱 r aux_sym_9862 aux_sym_6448 hr hrM h_step_21353
  have hG := (h_step_1052 D (S.C D) 3 T o m h0 dvd_rfl hIs).2
  have hL := h_step_48327 D (S.C D) 3 T o m h0 dvd_rfl hIs
  obtain ⟨Δ, -, hΔ, -⟩ := hL.1 r 3 𝔱
  have hK := h_step_29960 D (S.C D) 3 T o m h0 dvd_rfl hIs
  have hE := h_step_37207 S hS D (o.pr x) 𝔱 3 T o m aux_sym_9862 h0 dvd_rfl hIs
  have h_step_7740 : aux_sym_1633 fun p v => ∀ d α y, aux_sym_10430 D D d α → auxDef_8790 v (S.C D) y → auxDef_8790 v (S.C D) (aux_sym_79 α y) := by
    obtain ⟨N₀, hN₀, hA⟩ := hS D D
    exact ⟨N₀, hN₀, fun p hp hd V _ h => (hA p hp hd ⟨V, h⟩).2.1⟩
  have h_step_26073 : aux_sym_1633 fun p v => m.aux_sym_3628 v.V x := by
    obtain ⟨N, hN, h⟩ := (h_step_26386 T m m).2 x hxQ
    exact ⟨N, hN, fun p hp hd V hV _ => h p hp hd V hV⟩
  have aux_sym_8036 : aux_sym_1633 fun p (_ : aux_sym_360 p) => p ≠ r :=
    ⟨r, hr.pos, fun p _ hd _ _ _ e => hd (e ▸ dvd_rfl)⟩
  obtain ⟨K, hKf, hR⟩ := aux_lem_21700 h_step_34500 (aux_lem_21700 h_step_31707 (aux_lem_21700 hE h_step_21353))
  obtain ⟨N, hN, aux_sym_3246⟩ := aux_lem_23405 hR (aux_lem_23405 h_step_37258.1 (aux_lem_23405 hG
    (aux_lem_23405 hL.2.1 (aux_lem_23405 hK (aux_lem_23405 h_step_7740 (aux_lem_23405 h_step_26073 aux_sym_8036))))))
  refine ⟨r, N, K, hr, h_step_19499, hN, hKf, fun p hp h_step_13302 v => ?_⟩
  obtain ⟨h_step_37551, hunr, ⟨hgd, h_step_4018, -⟩, aux_sym_7560, hkp, aux_sym_8854, aux_sym_2202, hpr⟩ := aux_sym_3246 p hp h_step_13302 v.V v.lt v.lt
  refine ⟨hunr, fun h1 => ?_⟩
  obtain ⟨⟨δ', hS2⟩, hb, he, hd⟩ := h_step_37551 h1
  have h_step_4636 : aux_sym_6522 v (o.pr x) 𝔱 δ' := of_complex_lem_662 hS2.aux_sym_7902
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := h_step_4636.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (h_step_29612 T m v.V p hgd x).1 aux_sym_2202
  obtain ⟨s, Φ, h_step_46061, -⟩ := hb δ x I τ h_step_4636 rfl hxQ hτ
  refine ⟨δ, hS2, ⟨hgd, ?_, ?_, ?_, ⟨s, Φ, I, τ, h_step_46061⟩, ?_⟩⟩
  · intro M' A hM' h_step_38963 h_step_21305
    obtain ⟨A', hA', h_step_55136, -⟩ := aux_sym_7560 M' 0 hM'
    refine h_step_21022 T m v.V p hgd A A' h_step_55136 (he M' 0 A' hM' hA') (fun g hg => ?_) h_step_38963
    obtain ⟨γ, hγ, h_step_9361⟩ := (hA' g).1 hg
    exact h_step_21305 g γ (aux_le_lem_834 3 M' hγ.1) h_step_9361
  · intro d g hd h_step_6652
    exact (hkp aux_sym_8854 d hd (Or.inr fun N A hN hA => he N 0 A hN hA) g h_step_6652 g (Subgroup.mem_zpowers g)).1
  · intro g y hy
    obtain ⟨d, hdk⟩ := (o.inj.2 (o.mat g)).1 ⟨g, rfl⟩
    have h2 := aux_sym_8854 d _ _ hdk ((h_step_4018 y).2 ⟨1, by simpa using hy⟩)
    rw [← o.eqv g y] at h2
    exact (h_step_4018 (g • y)).1 h2
  · refine ⟨Δ, fun g hg => ?_, hd Δ x hΔ rfl aux_sym_2202⟩
    obtain ⟨⟨j, hj⟩, hq⟩ := (hΔ g).1 hg
    refine ⟨r ^ (j + 1), Nat.Coprime.pow_left _ ((Nat.coprime_primes hr hp).2 (Ne.symm hpr)), ?_, aux_lem_23298 hq⟩
    rw [pow_succ]
    exact aux_lem_32993 hj hr.pos

end aux_sym_6671.aux_sym_3000
