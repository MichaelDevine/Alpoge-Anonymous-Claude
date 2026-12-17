import Proofs.IntermediateField.IntermediateFieldMatrixComplex
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixLe9
import Proofs.General.AuxLemmas1470

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.F.aux_sym_1183
open aux_sym_6671 aux_sym_6671.AuxStruct54
variable {a b k t x κ : ℕ}

theorem aux_le_lem_8309 (k x : ℕ) : x ≤ aux_sym_8248 k x := k.rec le_rfl fun _ h => h.trans Nat.lt_two_pow_self.le
theorem aux_eq_lem_7971 (j k x : ℕ) : aux_sym_8248 (j + k) x = aux_sym_8248 k (aux_sym_8248 j x) := k.rec rfl fun _ h => congrArg (2 ^ ·) h
theorem aux_le_lem_6580 (k : ℕ) (l : a ≤ b) : aux_sym_8248 k a ≤ aux_sym_8248 k b := k.rec l fun _ => Nat.pow_le_pow_right two_pos
theorem aux_le_lem_3308 (l : k ≤ t) (h : a ≤ b) : aux_sym_8248 k a ≤ aux_sym_8248 t b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
  exact (aux_le_lem_6580 k h).trans ((aux_le_lem_8309 j _).trans_eq (aux_eq_lem_7971 ..).symm)
theorem aux_sym_6826 (h : 4 ≤ t) (l : k ≤ t) : t ^ k ≤ aux_sym_8248 2 t := by
  refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le k).trans ((pow_mul ..).ge.trans
    (Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ l).trans ?_)))
  clear l
  change _ ≤ 2 ^ t
  induction t, h using Nat.le_induction with
  | base => decide
  | succ t u v => rw [pow_succ]; nlinarith
theorem aux_sym_373 (n δ e : ℕ) (h : 16 ≤ b) (l : 8 * b ≤ κ) (l' : a < κ) :
    (a + 1) * (aux_sym_8248 3 b * (aux_decl_357 n b (a * δ + 1) (16 * b * e) + 1)) ^ 8 ≤ aux_sym_1797 n κ δ e := by
  unfold aux_decl_357 aux_sym_1797
  have u : a * δ + 1 + 16 * b * e + b ≤ (δ + e + κ) ^ 3 := by
    have := Nat.mul_le_mul_right δ l'.le
    have := Nat.mul_le_mul_right e l
    have : 2 * (δ + e + κ) ^ 2 ≤ (δ + e + κ) ^ 3 := by rw [pow_succ' _ 2]; exact Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have k : κ ≤ δ + e + κ := le_add_self
  generalize δ + e + κ = x at *
  have v := (aux_le_lem_3308 (le_refl (n ^ 2 + 60)) (u.trans (aux_sym_6826 (by omega) (by omega)))).trans_eq (aux_eq_lem_7971 ..).symm
  have w : aux_sym_8248 3 b ≤ aux_sym_8248 (2 + (n ^ 2 + 60)) x := aux_le_lem_3308 (by omega) (by omega)
  have z := aux_le_lem_8309 (2 + (n ^ 2 + 60)) x
  refine le_trans ?_ (((aux_sym_6826 (k := 25) (by omega) (by omega)).trans_eq (aux_eq_lem_7971 (2 + (n ^ 2 + 60)) 2 x).symm).trans (aux_le_lem_3308 (by omega) le_rfl))
  generalize aux_sym_8248 (2 + (n ^ 2 + 60)) x = y at *
  exact (Nat.mul_le_mul (by omega : _ ≤ y) (Nat.pow_le_pow_left (Nat.mul_le_mul w ((Nat.succ_le_succ v).trans
    (by nlinarith : y + 1 ≤ y * y))) 8)).trans_eq (by ring)
variable {n r M : ℕ} {L : MatrixSumStruct n} {J : Fin n → ℝ} {θ : Fin r → aux_sym_2504 L J → ℂ} {ζ : ℂ}
theorem aux_lem_9369 (h : AuxNs400 L J θ M a ζ) (l : a ≤ b) : AuxNs400 L J θ M b ζ :=
  have s : ∀ {σ} {P : MvPolynomial σ ℤ}, aux_sym_1601 a P → aux_sym_1601 b P := fun u => ⟨u.1.trans l, fun m => (u.2 m).trans (Nat.cast_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩, h.ne, h.sep, h.alg.imp fun _ u => ⟨u.1, s u.2.1, u.2.2⟩,
    h.eqn.imp fun _ u => u.imp fun _ u => ⟨fun P m => s (u.1 P m), u.2⟩⟩
theorem aux_lem_30470 {C} (h : AuxNs203 L J θ M ζ C a) (p : 0 < a) (l : a ≤ b) : AuxNs203 L J θ M ζ C b := fun Γ u v V w =>
  ⟨(h Γ u v V w).1, fun δ d e K e0 k z c => let ⟨a1, a2, a3⟩ := (h Γ u v V w).2 δ d e K e0 k z c
    ⟨a1, a2, fun W o => ⟨(a3 W o).1, (a3 W o).2.imp fun _ s => ⟨s.1, s.2.imp fun _ q => ⟨fun x m i => (q.1 x m i).trans (by
      rw [← Nat.cast_mul]
      rcases (C δ 1 * d).eq_zero_or_pos with y | y
      · rw [y, Nat.cast_zero, zero_pow p.ne']; positivity
      · exact pow_le_pow_right₀ (Nat.one_le_cast.2 y) l), q.2⟩⟩⟩⟩⟩
theorem fin (sp : schemeIntermediateFieldDef) (fr : auxDef_9597) {S : aux_sym_10109} {D : AuxStruct54} {θ : Fin r → aux_sym_2504 D.L D.y₀ → ℂ} (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M)
    (z : (S.C D).ζ M ∈ IntermediateField.adjoin ℚ {ζ}) (aux_sym_1403 : AuxNs400 D.L D.y₀ θ M t ζ) (w : aux_sym_6157 D ((S.C D).θ M) θ ζ a)
    (d : AuxStruct249 D M ((S.C D).θ M) b (aux_decl_357 D.n b)) (c : auxDef_4024 D M ((S.C D).θ M) b) (h : 16 ≤ b) (q : (S.C D).r M ≤ b) (l : 8 * b ≤ κ)
    (l' : a < κ) : AuxNs203 D.L D.y₀ θ M ζ (aux_sym_1797 D.n κ) κ := by
  refine aux_lem_30470 (of_complex_lem_579 w (fr D M _ _ _ M0 aux_sym_7414 ((S.C D).base M M0 aux_sym_7414).1 ζ b _ ?_ (sp S D M M0 aux_sym_7414 ζ z) d c h
    ((Fintype.card_fin _).trans_le q)) fun δ e => aux_sym_373 _ δ e h l l') (by omega) l
  obtain ⟨P, p0, -, p⟩ := aux_sym_1403.alg
  by_contra k
  exact p0 (algebraicIndependent_iff.1 (algebraicIndependent_unique_type_iff.2
    fun a => k ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 a)) P p)

theorem aux_lem_18657 : auxDef_10195 := fun sp fr aux_sym_822 aux_sym_5355 ⟨S, h⟩ aux_sym_1254 n L J M _ m _ M0 aux_sym_7414 _ => by
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : AuxStruct54, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J := ⟨⟨n, L, J, m⟩, rfl, .rfl, .rfl⟩
  subst e e'
  obtain ⟨B, z⟩ := (S.C D).base M M0 aux_sym_7414
  have s₀ := sp S D M M0 aux_sym_7414 _ (IntermediateField.mem_adjoin_simple_self ℚ _)
  obtain ⟨R, r, a, θ, ζ, z', aux_sym_1403, t⟩ := aux_sym_5355 D M _ _ _ M0 aux_sym_7414 B (s₀.sub _ s₀.top).2 _ z
  obtain ⟨b₀, c⟩ := aux_sym_822 S h D M M0 aux_sym_7414
  obtain ⟨b₁, d⟩ := aux_sym_1254 D (S.C D) M M0 aux_sym_7414
  obtain ⟨b, hb⟩ : ∃ b, 16 + b₀ + b₁ + R + a + (S.C D).r M ≤ b := ⟨_, le_rfl⟩
  exact ⟨8 * b, r, θ, ζ, aux_lem_9369 aux_sym_1403 (by omega), fin sp fr M0 aux_sym_7414 z' aux_sym_1403 t (d b (by omega)) (c b (by omega)) (by omega) (by omega)
    le_rfl (by omega)⟩

theorem aux_sym_4428 {F : ℕ → ℕ} (g : AuxStruct114 F) (h : ∀ R, aux_sym_6058 R → F R ≤ ack 18 R) (s : ℕ) : 8 * F (F (s + 65536)) ≤ aux_sym_10288 s := by
  have b : aux_sym_6058 (s + 65536) := le_add_self
  have aux_sym_8407 : aux_sym_6058 (F (s + 65536)) := b.trans (aux_sym_4729.J.aux_le_lem_12 g _)
  have u : s + 65536 ≤ ack 20 (s + 5) := by
    have := aux_sym_4729.J.aux_decl_751 (m := 19) (i := 3) (by decide) (by decide) (s + 4)
    have := lt_ack_right (19 + 1) (s + 4)
    rw [ack_succ_succ]
    refine le_trans ?_ (ack_mono_left _ (show 2 ≤ 19 by decide))
    simp only [ack_two]
    omega
  have k : ∀ {x y}, x ≤ ack 20 y → ack 18 x ≤ ack 20 (y + 1) := fun l =>
    (ack_le_ack (by decide) l).trans_eq (ack_succ_succ 19 _).symm
  exact (AuxNs4961.aux_sym_255 (j := 0) (aux_sym_8407.trans (aux_sym_4729.J.aux_le_lem_12 g _)) (le_trans (by decide) (aux_sym_8407.trans (aux_sym_4729.J.aux_le_lem_12 g _))) le_rfl).trans
    ((ack_mono_left _ (show 6 ≤ 18 by decide)).trans ((k ((h _ aux_sym_8407).trans (k ((h _ b).trans (k u))))).trans (aux_sym_4729.J.aux_decl_43 20 (by omega))))
theorem aux_lem_27367 : auxDef_6071 := fun sp fr mv F ok aux_sym_2765 => by
  suffices h : AuxNs366 fun {n} L J M s => ∃ (r : ℕ) (θ : Fin r → aux_sym_2504 L J → ℂ), ∃ ζ, AuxNs400 L J θ M (aux_sym_10288 s) ζ ∧
      AuxNs203 L J θ M ζ (aux_sym_1797 n (aux_sym_10288 (aux_sym_10288 s))) (aux_sym_10288 (aux_sym_10288 s)) from
    ⟨h, fun n L J M s a b c d e => let ⟨r, θ, ζ, u, _⟩ := h n L J M s a b c d e; ⟨r, θ, ζ, u⟩⟩
  intro n L J M s m aux_sym_10448 M0 aux_sym_7414 l
  have g := ok.aux_sym_8744.1.toAuxStruct114
  have b : aux_sym_6058 (s + 65536) := le_add_self
  have r := aux_sym_4729.J.aux_le_lem_12 g
  have aux_sym_8008 : ∀ {x}, s ≤ x → aux_sym_270 L x := fun o => ⟨aux_sym_10448.1.trans o, fun a j k => (aux_sym_10448.2 a j k).trans (Int.ofNat_le.2 o)⟩
  obtain ⟨J', aux_sym_7167, aux_sym_4350⟩ := ok.aux_sym_3129 n L _ b (aux_sym_8008 le_self_add) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : AuxStruct54, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ aux_sym_7167⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : aux_sym_2788 D (F (s + 65536)) := ⟨b.trans (r _), aux_sym_8008 (le_self_add.trans (r _)), aux_sym_4350⟩
  have l : AuxNs34 M (F (s + 65536)) := ⟨M0, aux_sym_7414, l.trans (le_self_add.trans (r _))⟩
  obtain ⟨S, N, aux_sym_6833⟩ := aux_exists_lem_475 ok.aux_sym_5355
  obtain ⟨a, a1, q, θ, ζ, z, aux_sym_1403, t⟩ := aux_sym_2765 D _ M _ sd (aux_sym_6833 D) l
  have k := aux_sym_4428 g ok.aux_sym_8744.2 s
  have k' := aux_le_lem_151 (aux_sym_10288 s)
  have b' : 65536 ≤ F (F (s + 65536)) := sd.1.trans (r _)
  obtain ⟨θ', u⟩ := (mv _ _ J m _ aux_sym_7167).2 M (aux_sym_10288 s) q θ ζ _ _ (aux_lem_9369 aux_sym_1403 (by omega)) (fin sp fr M0 aux_sym_7414 z aux_sym_1403 t (ok.aux_sym_10990 D _ M _ sd (aux_sym_6833 D) l)
    (ok.aux_sym_822 D _ M _ sd (aux_sym_6833 D) l) (by omega) ((N.nm D M _ sd l).r.trans (ok.aux_sym_8744.1.aux_sym_1305 _)) (k.trans k') (by omega))
  exact ⟨q, θ', ζ, u⟩

end aux_sym_4729.F.aux_sym_1183
