import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom25
import Proofs.IntermediateField.IntermediateFieldComplexCardLe
import Proofs.Norm.NormLe3
import Proofs.Matrix.MatrixSubgroupFinset

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace aux_sym_4729.AuxNs6148.AuxNs2935
open aux_sym_6671 aux_sym_4729.K aux_sym_4729.U.aux_sym_3755 aux_sym_4729.F.aux_sym_1183 AuxNs6332 Matrix

theorem aux_le_lem_9793 {c x κ κ' : ℕ} (n δ e : ℕ) (h : c ≤ κ') (h' : x ≤ aux_sym_1797 n κ' δ e) (l : κ' + 1 ≤ κ) : c * x ≤ aux_sym_1797 n κ δ e := by
  have u : ∀ m x, aux_sym_8248 m x < aux_sym_8248 m (x + 1) := fun m x => m.rec x.lt_succ_self fun _ => Nat.pow_lt_pow_right one_lt_two
  have v : ∀ m x, aux_sym_8248 (m + 2) x * aux_sym_8248 (m + 2) x ≤ aux_sym_8248 (m + 2) (x + 1) := fun m x => by
    change 2 ^ 2 ^ aux_sym_8248 m x * 2 ^ 2 ^ aux_sym_8248 m x ≤ 2 ^ 2 ^ aux_sym_8248 m (x + 1)
    rw [← pow_add, ← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (u m x))
  exact (Nat.mul_le_mul (h.trans (le_add_self.trans (F.aux_sym_1183.aux_le_lem_8309 _ _))) h').trans ((v (n ^ 2 + 97) _).trans (aux_le_lem_6580 _ (by omega)))
theorem aux_lem_19794 {n r M s a b : ℕ} {L : MatrixSumStruct n} {J} {θ : Fin r → aux_sym_2504 L J → ℂ} {ζ C} (h : auxDef_3491 L J θ M s ζ C a) (p : 0 < a) (l : a ≤ b) :
    auxDef_3491 L J θ M s ζ C b := fun Γ u V w r' Θ δ d e K e0 k z c c' => let ⟨a1, a2, a3⟩ := h Γ u V w r' Θ δ d e K e0 k z c c'
  ⟨a1, a2, fun W o => ⟨(a3 W o).1, (a3 W o).2.imp fun _ s => ⟨s.1, s.2.imp fun _ q => ⟨fun x m i => (q.1 x m i).trans (by
    rw [← Nat.cast_mul]
    rcases (C δ 1 * d).eq_zero_or_pos with y | y
    · rw [y, Nat.cast_zero, zero_pow p.ne']; positivity
    · exact pow_le_pow_right₀ (Nat.one_le_cast.2 y) l), q.2⟩⟩⟩⟩
theorem aux_sym_175 {D : AuxStruct54} (M : ℕ) {Γ : Subgroup (aux_sym_5527 D.n)} (h : ∀ γ ∈ Γ, auxDef_4889 D.L D.y₀ γ) :
    ∃ Λ, D.aux_sym_5807 M ≤ Λ ∧ Λ ≤ D.aux_sym_5807 1 ∧ ∀ T, aux_sym_1032 (D.aux_sym_5807 M) (aux_sym_1032 Γ T) = aux_sym_1032 Λ T := by
  have one : ∀ γ, γ ∈ D.aux_sym_5807 1 ↔ auxDef_4889 D.L D.y₀ γ := fun γ => ((L.aux_lem_8125 D 1).1 γ).trans (and_iff_left fun i j => by simp)
  have le : D.aux_sym_5807 M ≤ D.aux_sym_5807 1 := fun β b => (one β).2 (((L.aux_lem_8125 D M).1 β).1 b).1
  have nm : ∀ γ ∈ Γ, ∀ β ∈ D.aux_sym_5807 M, γ * β * γ⁻¹ ∈ D.aux_sym_5807 M := fun γ a β b => ((L.aux_lem_8125 D M).1 _).2
    ⟨(one _).1 (mul_mem (mul_mem ((one γ).2 (h γ a)) (le b)) (inv_mem ((one γ).2 (h γ a)))), fun i j => by
      rw [show (γ * β * γ⁻¹).1 - 1 = γ.1 * (β.1 - 1) * γ⁻¹.1 by
        rw [mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul, Units.val_mul], mul_apply]
      refine Finset.dvd_sum fun k _ => Dvd.dvd.mul_right ?_ _
      rw [mul_apply]
      exact Finset.dvd_sum fun l _ => ((((L.aux_lem_8125 D M).1 β).1 b).2 l k).mul_left _⟩
  have am : ∀ (a b : aux_sym_5527 D.n) x, aux_sym_47 (a * b) x = aux_sym_47 a (aux_sym_47 b x) := fun a b x =>
    (congrArg (· *ᵥ x) (L.aux_eq_lem_4990 a b)).trans (mulVec_mulVec ..).symm
  refine ⟨{ carrier := {g | ∃ γ ∈ Γ, g * γ⁻¹ ∈ D.aux_sym_5807 M}
            mul_mem' := fun ⟨γ, u, p⟩ ⟨δ, v, q⟩ => ⟨γ * δ, mul_mem u v, by simpa [mul_assoc] using mul_mem p (nm γ u _ q)⟩
            one_mem' := ⟨1, one_mem _, by simp⟩
            inv_mem' := fun ⟨γ, u, p⟩ => ⟨γ⁻¹, inv_mem u, by simpa [mul_assoc] using nm γ⁻¹ (inv_mem u) _ (inv_mem p)⟩ },
    fun β b => ⟨1, one_mem _, by simpa using b⟩, fun g ⟨γ, u, p⟩ => by simpa using mul_mem (le p) ((one γ).2 (h γ u)), fun T => Set.ext fun y =>
      ⟨fun ⟨β, b, _, ⟨γ, u, x, m, rfl⟩, e⟩ => ⟨β * γ, ⟨γ, u, by simpa using b⟩, x, m, e.trans (am ..).symm⟩,
        ?_⟩⟩
  rintro ⟨g, ⟨γ, u, p⟩, x, m, e⟩
  exact ⟨_, p, _, ⟨γ, u, x, m, rfl⟩, by rw [e, ← am, inv_mul_cancel_right]⟩

theorem top : auxDef_6280 := fun sp fr aux_sym_1850 aux_sym_10448 mv tr aux_sym_5190 aux_sym_4369 cm F ok aux_sym_3555 eq n L J M s m sl M0 aux_sym_7414 l r θ ζ aux_sym_1403 => by
  have g := ok.aux_sym_8744.1.toAuxStruct114
  have b : aux_sym_6058 (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (aux_sym_6872 g b).aux_sym_326 i := fun i => le_self_add.trans ((aux_sym_6872 g b).up (Nat.zero_le i))
  have aux_sym_8008 : ∀ i, aux_sym_270 L ((aux_sym_6872 g b).aux_sym_326 i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', aux_sym_7167, aux_sym_4350⟩ := ok.aux_sym_3129 n L _ b (aux_sym_8008 0) J m
  obtain ⟨θ', aux_sym_1403, back⟩ := mv n L J m J' aux_sym_7167 M s r θ ζ aux_sym_1403
  refine back _ _ _ ?_
  clear back
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : AuxStruct54, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ aux_sym_7167⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : aux_sym_2788 D ((aux_sym_6872 g b).aux_sym_326 1) := ⟨(aux_sym_6872 g b).aux_sym_8675 1, aux_sym_8008 1, aux_sym_4350⟩
  have lv : AuxNs34 M ((aux_sym_6872 g b).aux_sym_326 1) := ⟨M0, aux_sym_7414, l.trans (o 1)⟩
  obtain ⟨S, N, aux_sym_6833⟩ := aux_exists_lem_475 ok.aux_sym_5355
  have e2 := (aux_sym_6872 g b).aux_decl_289 1
  have u0 : aux_sym_849 ((aux_sym_6872 g b).aux_sym_326 1) ≤ (aux_sym_6872 g b).aux_sym_326 2 := (ok.aux_sym_8744.1.aux_sym_1305 _).trans e2.ge
  obtain ⟨n1, ⟨k₀, aux_sym_6544, bs⟩, -, aux_sym_9071, -⟩ := N.nm D M _ sd lv
  have : aux_sym_2733 (aux_sym_6872 g b) ((S.C D).r M) 2 := ⟨n1.trans u0⟩
  have : aux_sym_2733 (aux_sym_6872 g b) r 0 := ⟨aux_sym_1403.card.trans (o 0)⟩
  obtain ⟨Θ, k, a, aux_sym_5336, ch, aux_sym_7635, aux_sym_7769⟩ := aux_sym_1850 D M k₀ _ _ r θ' _ ζ M0 aux_sym_7414 bs ((aux_sym_6872 g b).aux_sym_8675 2) (aux_sym_6544.trans u0) (aux_lem_9369 aux_sym_1403 (o 2))
  have : aux_sym_2733 (aux_sym_6872 g b) k 2 := ⟨aux_sym_5336⟩
  obtain ⟨α, a1, a2, a3⟩ := G.aux_eq_lem_11999 (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.aux_sym_8744 D D α 0 M M _ sd sd lv lv a1 (fun _ => aux_lem_1807 sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have aux_sym_8322 : aux_sym_7604 ((aux_sym_6872 g b).aux_sym_326 9) (· ∈ aux_sym_10149 D.X ((S.C D).θ M)) := P.aux_lem_13039 ((((aux_sym_7622.aux_decl_157 (s := aux_sym_6872 g b) (P.aux_lem_13039 gp u0)).comp _
    (fun x => (x, x)) _).aux_decl_314 fun _ x => ⟨fun ⟨y, m, s, s0, e⟩ => ⟨y, m, s, s, s0, s0, Prod.ext e e⟩,
      fun ⟨y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩).h) ((aux_sym_6872 g b).up (by decide))
  have B := ((S.C D).base M M0 aux_sym_7414).1
  obtain ⟨a', x1, aux_sym_9368⟩ := aux_sym_10448 D M _ _ _ M0 aux_sym_7414 B _ k a ch.hom.1 ch.hom.2 aux_sym_7635 _ ((aux_sym_6872 g b).aux_sym_8675 9) (aux_sym_5 _ _ _) (aux_sym_5 _ _ _) (aux_sym_5 _ _ _) aux_sym_8322
    (P.aux_lem_13039 aux_sym_7769 (aux_sym_4865 g b 2 7 le_rfl))
  obtain ⟨-, -, ξ, aux_sym_7014, aux_sym_619, aux_sym_2634, -⟩ := K.AuxNs366.aux_sym_4696 ((aux_sym_6872 g b).aux_sym_326 19) {z | aux_sym_1701 ((aux_sym_6872 g b).aux_sym_326 19) z} ((aux_sym_6872 g b).aux_sym_8675 19) fun _ => id
  have aux_sym_6603 : ∀ z, aux_sym_1701 ((aux_sym_6872 g b).aux_sym_326 19) z → z ∈ IntermediateField.adjoin ℚ {ξ} := fun z h => aux_sym_2634 ▸ IntermediateField.subset_adjoin _ _ h
  have aux_sym_4428 := G.aux_le_lem_10362 g ok.aux_sym_8744.2 s b
  have aux_sym_6691 : 65536 ≤ (aux_sym_6872 g b).aux_sym_326 2 := (aux_sym_6872 g b).aux_sym_8675 2
  have aux_sym_10990 := ok.aux_sym_10990 D _ M _ sd (aux_sym_6833 D) lv
  have aux_sym_822 := ok.aux_sym_822 D _ M _ sd (aux_sym_6833 D) lv
  beta_reduce at aux_sym_10990 aux_sym_822
  rw [show F ((aux_sym_6872 g b).aux_sym_326 1) = (aux_sym_6872 g b).aux_sym_326 2 from e2.symm] at aux_sym_10990 aux_sym_822
  have ch' : AuxStruct68 D _ θ' Θ k (k₀ - 1) a' := ⟨ch.cone, ⟨ch.hom.1, fun m => (x1 m).1⟩, fun y u => G.aux_lem_29024 (ch.par y u) (aux_sym_9368 y u), ch.inv⟩
  have sc := sp S D M M0 aux_sym_7414 ξ (aux_sym_6603 _ (aux_lem_27089 aux_sym_9071 (u0.trans (aux_sym_6872 g b).up)))
  have : aux_sym_2733 (aux_sym_6872 g b) s 0 := ⟨o 0⟩
  have : aux_sym_2733 (aux_sym_6872 g b) M 0 := ⟨l.trans (o 0)⟩
  have : aux_sym_2733 (aux_sym_6872 g b) D.n 0 := ⟨(aux_sym_8008 0).1⟩
  have : aux_sym_2733 (aux_sym_6872 g b) k₀ 2 := ⟨aux_sym_6544.trans u0⟩
  refine ⟨aux_lem_19794 (aux_sym_5190 D M s r θ' ζ ((aux_sym_6872 g b).aux_sym_326 2) ((aux_sym_6872 g b).aux_sym_326 10) _ _ _ M0 aux_sym_7414 aux_sym_1403 (e2 ▸ (aux_sym_3555 D _ sd).2.2 1 one_pos (aux_sym_5 _ _ _)) (aux_sym_5 _ _ _) (by omega)
    (tr D M _ _ _ M0 aux_sym_7414 B r θ' Θ k _ a' ξ ((aux_sym_6872 g b).aux_sym_326 20) _ _ ch' (aux_sym_5 _ _ _) (aux_sym_5 _ _ _) (aux_sym_5 _ _ _) (aux_sym_5 _ _ _) (aux_lem_27089 aux_sym_7014 (aux_sym_4865 g b 19 1 le_rfl))
      (fun m i => aux_sym_6603 _ (aux_lem_27089 ((x1 m).2.2 i) (aux_sym_4865 g b 9 10 le_rfl))) (fun σ f y u => (sc.aux_sym_7594 σ f y u).imp fun _ c => c.1.2)
      (fr D M _ _ _ M0 aux_sym_7414 B ξ _ _ aux_sym_619.tower_top.isAlgebraic sc aux_sym_10990 aux_sym_822 (by omega) (aux_sym_5 _ _ _)))
    fun δ e => aux_le_lem_9793 (κ' := (aux_sym_6872 g b).aux_sym_326 30) _ δ e (aux_sym_5 _ _ _) (aux_sym_10287.aux_lem_805 _ δ e (aux_sym_5 _ _ _) (aux_sym_6872 g b).up (aux_sym_5 _ _ _) (aux_sym_5 _ _ _))
      ((aux_sym_5 (aux_sym_6872 g b) _ 99).trans aux_sym_4428)) (by omega) ((aux_sym_5 (aux_sym_6872 g b) _ 99).trans aux_sym_4428), fun Γ ar T => ⟨fun ω ⟨E, c, d, t⟩ => ?_, cm D M Γ M0 ar T⟩⟩
  have b' : aux_sym_6058 (ω + s + 65536) := le_add_self
  have up : ∀ i, (aux_sym_6872 g b).aux_sym_326 i ≤ (aux_sym_6872 g b').aux_sym_326 i := fun i => g.mono.iterate i (show s + 65536 ≤ ω + s + 65536 by omega)
  have o' : ω ≤ (aux_sym_6872 g b').aux_sym_326 1 := (show ω ≤ ω + s + 65536 by omega).trans ((aux_sym_6872 g b').up (Nat.zero_le 1))
  have aux_sym_6886 : ∀ {σ} {P : MvPolynomial σ ℂ} {x y}, AuxNs30 x P → x ≤ y → AuxNs30 y P := fun p l => ⟨p.1.trans l, fun i => aux_lem_27089 (p.2 i) l⟩
  obtain ⟨Λ, u, v, w⟩ := aux_sym_175 M ar.1
  obtain ⟨𝒢, g1, g2⟩ := eq D _ M _ (aux_lem_30134 sd (up 1)) (aux_sym_6833 D) ⟨M0, aux_sym_7414, lv.2.2.trans (up 1)⟩ Λ u v (aux_sym_1032 (D.aux_sym_5807 M) T)
    ⟨E, fun a h i => (c a h i).trans (Nat.cast_le.2 o'), d, (congrArg _ t).trans (w _)⟩
  obtain ⟨η, ⟨P, p⟩, 𝓔, x, y⟩ := aux_sym_4369 D _ r _ θ' Θ k _ a' ((aux_sym_6872 g b').aux_sym_326 20) _ ch' ((aux_sym_6872 g b').aux_sym_8675 20) ((aux_sym_5 _ _ 20).trans (up 20))
    ((aux_sym_5 _ _ 20).trans (up 20)) ((aux_sym_5 _ _ 20).trans (up 20)) (fun m => aux_sym_6886 (x1 m).2 ((aux_sym_4865 g b 9 11 le_rfl).trans (up 20)))
    (P.aux_lem_13039 aux_sym_8322 ((aux_sym_5 _ _ 20).trans (up 20))) ⟨𝒢, fun P h => aux_sym_6886 (g1 P h) (((aux_sym_6872 g b').aux_decl_289 1).ge.trans (aux_sym_6872 g b').up), g2⟩
  have e := ((aux_sym_4865 (k := 60) g b' 20 7 le_rfl).trans (aux_sym_6872 g b').up).trans (G.aux_le_lem_10362 g ok.aux_sym_8744.2 (ω + s) b')
  have z : ∀ {σ} {P : MvPolynomial σ ℤ}, aux_sym_1601 _ P → aux_sym_1601 _ P := fun u => ⟨u.1.trans e, fun m => (u.2 m).trans (Nat.cast_le.2 e)⟩
  exact ⟨η, ⟨P, p.1, z p.2.1, p.2.2⟩, 𝓔, fun P h => z (x P h), y⟩

end aux_sym_4729.AuxNs6148.AuxNs2935
