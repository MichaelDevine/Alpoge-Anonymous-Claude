module

public import Proofs.WittVector.WittNumberFieldPlace
public import Proofs.WittVector.WittMvpolyPoly26
public import Proofs.WittVector.WittMvpolyIdeal3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.AuxNs272.AuxNs5203 aux_sym_5167.V.AuxNs272.Affine
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)

section elimination
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] in
private theorem aux_lem_25201 (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    aux_sym_2528 p dep K (X l) = X (aux_sym_9444.aux_decl_417 h0 l) ^ p ^ (dep l - 1) := by
  rw [aux_sym_2528, aeval_X, ← aux_sym_9444.coeff_lem_88 (p := p) (aux_sym_9444.aux_decl_417 h0 l)]
  rfl

private theorem mvpoly_ne_zero_lem_22 [Finite ι] (h1 : ∀ l, dep l = 1) {Q : AuxStruct4 K dep} {γ : ℝ}
    (hQ : Q ≠ 0) (hγ : Q ∈ submoduleDef_85 p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧
      aux_sym_2528 p dep K h = Q := by
  have := Fintype.ofFinite ι
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := aux_sym_9444.aux_lem_25906 (aux_lem_25201 (p := p) h0) (R := Q) fun b _ =>
    aux_sym_9444.aux_lem_18408 (fun l l' hl => congrArg (fun w : aux_sym_384 dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl
        (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have aux_sym_8036 : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have aux_sym_8921 : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← aux_sym_9444.finsupp_lem_33 (p := p) h0]
    exact aux_iff_lem_956.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 aux_sym_8036
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, aux_sym_8036, fun b hb => ?_, aux_sym_8921 a ha, hh⟩
  exact_mod_cast (aux_sym_8921 b (mem_support_iff.2 hb)).trans (aux_sym_8921 a ha).symm

private theorem aux_ne_zero_lem_1079 [Finite ι] [DecidableEq ι] [CharP K p] [Infinite K] {l : ι}
    (hl : 2 ≤ dep l) {Q : AuxStruct4 K dep} {γ : ℝ} {N : ℕ} (hQ : Q ≠ 0) (hγ : Q ∈ submoduleDef_85 p dep K 1 γ)
    (hN : γ ≤ N) (hp : N < p) :
    ∃ (Q' : AuxStruct4 K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ submoduleDef_85 p _ K 1 γ' ∧
      γ' ≤ ((N + 1) * N : ℕ) ∧ algHomDef_111 p dep _ K Q' ∈ aux_sym_7393 p 2 Q := by
  have := Fintype.ofFinite ι
  let y : aux_sym_384 dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, h_step_24658, hle₁, h_step_41229, hs₁⟩ :=
    aux_ne_zero_lem_655 hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := aux_ne_zero_lem_779 hy hy0 hQ₁ h_step_24658 hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := aux_sym_9444.aux_le_lem_6028 hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact aux_le_lem_845 h_step_41229 hD'

end elimination

private theorem mvpoly_ne_zero_of_prime_sum_lem (S N : ℕ) (p : ℕ) [Fact p.Prime] (hp : (N + 1) ^ 2 ^ S < p)
    (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] (dep : ι → ℕ)
    (Q : AuxStruct4 K dep) (γ : ℝ) (h0 : ∀ l, 1 ≤ dep l) (hS : ∑ l, (dep l - 1) ≤ S) (hQ : Q ≠ 0)
    (hγ : Q ∈ submoduleDef_85 p dep K 1 γ) (hN : γ ≤ N) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ (N + 1) ^ 2 ^ S ∧
      aux_sym_2528 p dep K h ∈ aux_sym_7393 p (2 * S) Q := by
  classical
  induction S generalizing N dep Q γ with
  | zero =>
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, h_step_36383, rfl⟩ := mvpoly_ne_zero_lem_22 h1 hQ hγ
    refine ⟨h, δ, hh, hδ, ?_, aux_sym_9444.aux_sym_8657 (by positivity) _⟩
    have : δ ≤ N := Nat.cast_le.1 (h_step_36383.trans_le hN)
    simp only [pow_zero, pow_one]
    omega
  | succ S ih =>
    have h_step_41110 : N + 1 ≤ (N + 1) ^ 2 ^ (S + 1) := Nat.le_self_pow (by positivity) _
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, h_step_36383, rfl⟩ := mvpoly_ne_zero_lem_22 h1 hQ hγ
      have : δ ≤ N := Nat.cast_le.1 (h_step_36383.trans_le hN)
      exact ⟨h, δ, hh, hδ, by omega, aux_sym_9444.aux_sym_8657 (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have aux_sym_7560 : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := aux_ne_zero_lem_1079 aux_sym_7560 hQ hγ hN (by omega)
    obtain ⟨hle, h_step_51736, hS'⟩ := aux_sym_9444.sum_le_lem_215 h0 aux_sym_7560 hS
    have aux_sym_5024 : ((N + 1) * N + 1) ^ 2 ^ S ≤ (N + 1) ^ 2 ^ (S + 1) := by
      rw [pow_succ', pow_mul]
      exact Nat.pow_le_pow_left (by rw [sq]; nlinarith [Nat.zero_le N]) _
    obtain ⟨h, δ, hh, hδ, h_step_22942, hb⟩ :=
      ih ((N + 1) * N) (aux_sym_5024.trans_lt hp) _ Q' γ' h_step_51736 hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, h_step_22942.trans aux_sym_5024, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← eq_of_mvpoly_lem_255 hle h_step_51736 h, h2]
    exact aux_le_lem_845 hD (aux_mem_lem_2607 hle hb)

private theorem aux_le_lem_3171 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : G^[3] b ≤ aux_sym_1727 G b := by
  have aux_sym_8526 : id ≤ G := fun x => by
    have h1 : x + 2 ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 x
    change x ≤ G x
    omega
  have hmono := Function.monotone_iterate_of_id_le aux_sym_8526
  refine hmono ?_ b
  have h1 : G^[1] b ≤ G^[99] b := hmono (by norm_num) b
  have h2 : 2 ^ 2 ≤ (b + 2) ^ (b + 2) :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 := hG.2 b
  simp only [Function.iterate_one] at h1
  omega

private theorem aux_le_lem_8798 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (s n k : ℕ) :
    (n * k + 1) ^ 2 ^ ((s + 1) * (n - 1)) + 2 * (s + 1) * n ≤ G^[3] (s + n + k) := by
  set b := s + n + k
  set y := G b
  set z := G y
  have hy : (b + 2) ^ (b + 2) ≤ y := hG.2 b
  have hz : (y + 2) ^ (y + 2) ≤ z := hG.2 y
  have hw : (z + 2) ^ (z + 2) ≤ G z := hG.2 z
  have hb2 : (b + 2) ^ 2 ≤ y := (Nat.pow_le_pow_right (by omega) (by omega)).trans hy
  have hyz : 2 ^ y ≤ z := (Nat.pow_le_pow_left (by omega) _).trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans hz)
  have hy2 : (y + 2) ^ 2 ≤ z := (Nat.pow_le_pow_right (by omega) (by omega)).trans hz
  have hsq : ∀ u v, u ≤ b + 2 → v ≤ b + 2 → u * v ≤ y := fun u v hu aux_sym_6589 =>
    (Nat.mul_le_mul hu aux_sym_6589).trans ((sq (b + 2)).symm.le.trans hb2)
  have hS : (s + 1) * (n - 1) ≤ y := hsq _ _ (by omega) (by omega)
  have hN : n * k ≤ y := hsq _ _ (by omega) (by omega)
  have hsn : (s + 1) * n ≤ y := hsq _ _ (by omega) (by omega)
  have aux_sym_5406 : (n * k + 1) ^ 2 ^ ((s + 1) * (n - 1)) ≤ (z + 1) ^ z :=
    (Nat.pow_le_pow_left (by nlinarith) _).trans (Nat.pow_le_pow_right (by omega)
      ((Nat.pow_le_pow_right (by omega) hS).trans hyz))
  have h_step_49902 : 2 * (s + 1) * n ≤ z := by
    have h1 : 2 * (s + 1) * n = 2 * ((s + 1) * n) := by ring
    have h2 : 2 * y ≤ (y + 2) ^ 2 := by nlinarith
    omega
  have hlast : (z + 1) ^ z + z ≤ (z + 2) ^ (z + 2) := by
    have h1 : (z + 1) ^ z ≤ (z + 2) ^ z := Nat.pow_le_pow_left (by omega) _
    have h2 : 1 ≤ (z + 2) ^ z := Nat.one_le_pow _ _ (by omega)
    calc (z + 1) ^ z + z ≤ (z + 2) ^ z + (z + 2) ^ z * z :=
          add_le_add h1 (Nat.le_mul_of_pos_left z h2)
      _ = (z + 2) ^ z * (z + 1) := by ring
      _ ≤ (z + 2) ^ z * (z + 2) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = (z + 2) ^ (z + 2) := by ring
  exact (show _ ≤ (z + 2) ^ (z + 2) by omega).trans hw

theorem aux_lem_22695 : AuxNs3801 := by
  intro clear G G' hG s n k hn
  have h_step_52168 : aux_sym_8606 G := hG.1
  set κ := (n * k + 1) ^ 2 ^ ((s + 1) * (n - 1))
  refine ⟨κ + 2 * (s + 1) * n, (aux_le_lem_8798 h_step_52168 s n k).trans
    ((aux_le_lem_3171 h_step_52168 _).trans (hG.2 _)), fun p _ hp K _ _ _ Q h_step_17208 h_step_17065 => ?_⟩
  classical
  obtain ⟨Qs, h_step_24991, aux_sym_446⟩ := clear p K (Fin s) n k Q hn h_step_17065
  have h_step_50796 : ev K _ (optionDef_136 p K s n) Qs = Q := by
    have h1 := aux_sym_446 (AuxNs536 K n (Fin s)) 1 (aux_sym_3790 p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, aux_eq_lem_5603] at h1
    exact h1
  have h_step_33900 : Qs ≠ 0 := fun h => h_step_17208 (by rw [← h_step_50796, h, map_zero])
  obtain ⟨h, δ, aux_sym_8602, hhom, h_step_22942, h_step_26455⟩ := mvpoly_ne_zero_of_prime_sum_lem ((s + 1) * (n - 1)) (n * k) p
    (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K (Option (Fin s)) (fun _ => n) Qs ((n * k : ℕ) : ℝ)
    (fun _ => hn) (by simp) h_step_33900 h_step_24991 le_rfl
  have h_step_26873 := submodule_le_lem_8 h_step_24991 (mem_of_mvpoly_lem_114 (fun _ => hn) hhom) h_step_26455
  obtain ⟨T, hT⟩ : ∃ T : Set (AuxNs536 K n (Fin s)), T = {x | ∃ J : aux_sym_87 fun _ : Fin s => n,
      aux_sym_377 p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ submoduleDef_45 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q} :=
    ⟨_, rfl⟩
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    have := Nat.sub_le n 1
    nlinarith
  have key : ∀ I : aux_sym_87 fun _ : Option (Fin s) => n, aux_sym_377 p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ) →
      ∀ A ∈ submoduleDef_45 p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ),
      ev K _ (optionDef_136 p K s n) (D p K I Qs * A) ∈ Submodule.span K T := by
    intro I hI A hA
    have hI' : aux_sym_377 p 1 I ≤ ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := by exact_mod_cast hI
    have hw := finsupp_le_lem_20 (p := p) hn hI'
    obtain ⟨t, c, aux_sym_4200, hc⟩ := finset_finsupp_ne_zero_of_witt_lem (k := k)
      (N := 2 * ((s + 1) * (n - 1)) * p ^ (n - 1) + 1) (Nat.succ_pos _) aux_sym_446 I
      (by push_cast at hw ⊢; linarith)
    rw [map_mul, aux_sym_4200, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases h_step_15598 : c J = 0
    · rw [h_step_15598, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hc J h_step_15598
    have hA' : A ∈ submoduleDef_45 p _ K 1 (κ : ℝ) :=
      aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hA a ha).trans (by exact_mod_cast h_step_22942)
    have h1 : c J ∈ submoduleDef_45 p _ K 1 ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) :=
      aux_mem_lem_1207 hn hcF (hJI.trans hw)
    have h2 := aux_sym_3570 h1 (mem_of_option_lem_6 hn hA')
    refine Submodule.subset_span ?_
    rw [hT]
    refine ⟨J, (le_of_finsupp_lem hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      c J * ev K _ (optionDef_136 p K s n) A,
      aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : ev K _ (optionDef_136 p K s n) (aux_sym_2528 p (fun _ : Option (Fin s) => n) K h) ∈
      Submodule.span K T := by
    refine (Submodule.span_le
      (p := (Submodule.span K T).comap (ev K _ (optionDef_136 p K s n)).toLinearMap)).2 ?_ h_step_26873
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [option_of_mvpoly_lem hn] at hσ
  subst hT
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : aux_sym_87 fun _ : Fin s => n, aux_sym_377 p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ submoduleDef_45 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ),
        (g i : AuxNs536 K n (Fin s)) = A * D p K J Q := fun i => (g i).2
  choose J aux_sym_5952 A hA hgA using hg
  refine ⟨m, J, fun i => f i • A i, aux_sym_8476 K s h, ne_zero_of_mvpoly_lem_4 hhom aux_sym_8602,
    (mvpoly_le_of_option_lem_10 hhom).trans (h_step_22942.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨aux_sym_5952 i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

end aux_sym_5167.V.aux_sym_7037.AuxNs207
