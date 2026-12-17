import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly51
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly39
import Proofs.NumberField.NumberFieldMvpolyIdeal3
import Proofs.NumberField.NumberFieldMvpolyFinrank58
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq9
import Proofs.MvPolynomial.MvpolyComplexLe
import Proofs.NumberField.NumberFieldMvpolyFinrankLe5
import Proofs.NumberField.NumberFieldMvpolyFinrank8

noncomputable section

open MvPolynomial NumberField Module aux_sym_4033 aux_sym_4033.aux_sym_7037 aux_sym_7646.E aux_sym_7646.E.aux_sym_515
open Filter hiding map

namespace aux_sym_7646.K.aux_sym_9993

def aux_sym_3450 (D : AuxStruct249) (k E : ℕ) : Prop := 0 < D.a ∧ True → D.AuxStruct92 k → matrixCoeffEvalDef (aux_sym_6188 D.y) (D.N - (D.n + 1)) D.e (aux_sym_3187 D.G) →
  ∃ p ≤ k, ∃ τ : Fin p → ℂ, optionDef_24 E k D.y τ ∧ AuxNs3684 k (aux_sym_3187 D.G) D.y τ

def finrankDef_15 : Prop := numberFieldDef_152 fun _ c _ N n d _ _ K _ _ F => True → ∀ M : ℕ, 0 < M →
  (aux_sym_10349 M fun O => AuxNs6688 (N - (n + 1)) d O F) → numberFieldFinrankAlgHomDef_6 (c * finrank ℚ K) (aux_sym_2926 c (finrank ℚ K) (M * |(discr K : ℝ)|)) F

theorem aux_sym_843 (o : AuxStruct3) (e : AuxStruct338) (aux_sym_7356 : ringHomDef_137) : complexDef_376 → E.auxDef_1232 → finrankRingHomComplexDef → numberFieldFinrankLogDef_19 → AuxNs3287 aux_sym_3450 → finrankDef_15 := by
  rintro gi ⟨c1, h1, H1⟩ ⟨cm, hm, aux_sym_10576⟩ ⟨E, pE, aux_sym_10146, h3, aux_sym_5587⟩ fd
  obtain ⟨c2, h2, H2⟩ := fd (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.fld_1204 _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((e.fld_1204 _ _).2 a b).2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have aux_sym_1945 : Computable fun σ => σ + c2 (σ + c1 σ + c1 σ) := ad i0 (h2.comp (ad (ad i0 h1) h1))
  have aux_sym_3954 : Computable fun u => cm u * (1 + 1) + ((aux_sym_10146 u + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) + 1 :=
    ad (ad (mu hm (cs _)) (ad (ad (mu (ad h3 (cs 1)) (cs _)) (ad (ad ((e.fld_1204 _ _).2 i0 i0).2.2.2 (cs 0)) (cs 1))) (cs 1))) (cs 1)
  refine ⟨_, aux_sym_3954.comp aux_sym_1945, fun σ s N n d a b K _ _ F sz a0 g aux_sym_3389 M M0 aux_sym_1573 => ?_⟩
  obtain ⟨H, H0, hH⟩ := aux_sym_515.aux_sym_7269 o.fld_2969 F
  obtain ⟨e', le, y, gc, hy⟩ := H1 σ s N n d a b K F sz a0 g M H M0 H0 hH aux_sym_1573
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨G, h_step_37178, aux_sym_3888, ap, gc'⟩ := aux_sym_10990 o aux_sym_7356 gi g φ y gc
  obtain ⟨k, aux_sym_878, P⟩ := H2 (σ + c1 σ + c1 σ) ⟨s, N, n, d, a, b, e', c1 σ, G, φ ∘ y, 0⟩ ⟨by dsimp only; omega, fun j => (aux_sym_3888 j).trans (by omega)⟩
  obtain ⟨p, aux_sym_8905, τ', aux_sym_3081, mv⟩ := P ⟨a0, aux_sym_3389⟩ (fun k _ => ap k) gc'
  obtain ⟨τ, rfl, h_step_53132⟩ := ((e.transfer _ K ℂ φ (E k) k p y).2 τ').1 aux_sym_3081
  obtain ⟨u, hu⟩ : ∃ u, u = σ + c2 (σ + c1 σ + c1 σ) := ⟨_, rfl⟩
  have ht := aux_sym_5587 u k p _ _ K y τ (by omega) aux_sym_8905 (Nat.mul_pos M0 d.factorial_pos) h_step_53132 fun O h i => (hy i).2 O h
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have aux_sym_8729 : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) D1
  simp only [← hu]
  exact aux_lem_9216 (Nat.mul_le_mul_right _ (by omega)) ((e.aux_sym_9467 (cm u) _ _ _ 1 _ 1 r1 aux_sym_8729).2.2.2.2.2.2.1 (one_mul _).ge).1
    (aux_sym_10576 u s N n d a b K F (by omega) a0 g k _ p φ y τ _ (by omega) (by omega) (aux_sym_8729.trans (e.aux_sym_9467 _ 0 _ 0 0 _ 1 r1 aux_sym_8729).1) (h_step_37178 ▸ mv) fun i =>
      aux_lem_29064 ((Real.exp_le_exp.2 (ht i)).trans (aux_sym_515.up e.aux_sym_9467 (aux_sym_10146 u) r1 M0 D1 (u := u) (by omega))) (o.fld_2969 K _).1)


theorem aux_sym_8214 : AuxStruct3 → AuxStruct338 → auxDef_9258 → finrankDef_15 → finrankCoeffDef_5 → E.finrankCoeffDef_2 fun _ _ _ => True := by
  rintro - e ⟨c₁, k₁, h₁⟩ ⟨c₂, k₂, h₂⟩ ⟨c₃, k₃, h₃⟩
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.fld_1204 _ _).2 a b).1
  have mu : ∀ {f : ℕ → ℕ}, Computable f → Computable fun σ => f σ * (1 + 1) := fun a => ((e.fld_1204 _ _).2 a (.const _)).2.1
  have ke := ad (ad (mu k₂) (ad (ad k₁ k₁) (.const 1))) (.const 1)
  refine ⟨_, ad (ad (mu (k₃.comp (ad .id k₂))) (ad (ad ke ke) (.const 1))) (.const 1), fun σ s N n d a b K _ _ F l a0 g aux_sym_3389 M M0 o => ?_⟩
  obtain ⟨p, f⟩ := h₁ σ s N n d a b K F l a0 g
  have r : 1 ≤ finrank ℚ K := finrank_pos
  have D : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have X : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (by exact_mod_cast M0) D
  have X' : (1 : ℝ) ≤ (M * c₁ σ : ℕ) * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.mul_pos M0 p) D
  have st : ∀ (c c' : ℕ) (H : ℝ), 1 ≤ H → H ≤ aux_sym_2926 c' (finrank ℚ K) (M * |(discr K : ℝ)|) →
      aux_sym_2926 c (finrank ℚ K) (M * |(discr K : ℝ)| * H) ≤ aux_sym_2926 (c * (1 + 1) + (c' + c' + 1) + 1) (finrank ℚ K) (M * |(discr K : ℝ)|) := fun c c' H H1 h => by
    have t := (e.aux_sym_9467 c' c' _ 0 0 _ 0 r X).1
    exact ((e.aux_sym_9467 c c _ _ 0 _ _ r (one_le_mul_of_one_le_of_one_le X H1)).2.2.1 le_rfl le_rfl ((mul_le_mul t h (by linarith) (by linarith)).trans
      (e.aux_sym_9467 c' c' _ 0 0 _ 0 r X).2.2.2.1)).trans ((e.aux_sym_9467 c _ _ _ 1 _ 0 r X).2.2.2.2.2.2.1 (one_mul _).ge).1
  obtain ⟨L, i₁, i₂, i₃, u, hL, hu⟩ := h₂ σ s N n d a b K F l a0 g aux_sym_3389 (M * c₁ σ) (Nat.mul_pos M0 p) fun O v => by
    rw [Nat.cast_mul, map_mul] at v
    have m := (O.valuation_le_one_iff _).2 (natCast_mem O M)
    have m' := (O.valuation_le_one_iff _).2 (natCast_mem O (c₁ σ))
    exact f O (m'.antisymm (v.ge.trans (mul_le_of_le_one_left' m))) (o O (m.antisymm (v.ge.trans (mul_le_of_le_one_right' m'))))
  have H1 := X'.trans (e.aux_sym_9467 (c₂ σ) 0 _ 0 0 _ 0 r X').1
  obtain ⟨w, hw⟩ := h₃ (σ + c₂ σ) s N n d a b K F (l.trans (Nat.le_add_right _ _)) a0 g M _ M0 H1 o
    ⟨L, i₁, i₂, i₃, u, hL.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), hu⟩
  refine ⟨w, fun α => ⟨(hw α).1, fun ι => ((hw α).2 ι).trans (st _ _ _ H1 ?_)⟩⟩
  rw [Nat.cast_mul, mul_right_comm]
  exact st _ _ _ (by exact_mod_cast p) (e.aux_sym_9467 0 0 _ 0 _ _ 0 r X).2.1

open aux_sym_4970.MvpolyComplexNs9 aux_sym_4033.aux_sym_7037.aux_sym_10384 in
theorem aux_sym_6762 (f : LogStruct8) (ge : auxDef_11992) (go : auxDef_14254) (aux_sym_1403 : complexDef_391) : auxDef_1988 aux_sym_3450 :=
  MvpolyComplexNs8.aux_sym_110 f.toAuxStruct41 ge go aux_sym_1403 (fun _ => True) (fun _ _ h => aux_decl_314 (aux_sym_10707 f.toAuxStruct41 h h) fun _ => by simp)
    (fun _ _ E k y τ => optionDef_24 E k y τ) fun Γ _ E b p y τ hT => f.fld_1838 Γ _ (aux_sym_7006 f.toAuxStruct41 hT) E b p y τ

theorem all (o : AuxStruct3) (e : AuxStruct338) (gi : complexDef_376) (aux_sym_7356 : ringHomDef_137) (fg : auxDef_3309) (fib : intermediateFieldAlgHomCoeffDef) (aux_sym_6746 : auxDef_6560) :
    E.AuxNs416 aux_sym_3450 := by
  intro D
  rcases D.b.eq_zero_or_pos with aux_sym_3389 | aux_sym_3389
  · exact (aux_lem_7771 o e gi aux_sym_7356 fg D).imp fun _ h E a => h E ⟨a.1, aux_sym_3389⟩
  by_cases h : ∀ e, aux_sym_49 D.n D.d D.a D.b e D.G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h
    exact ⟨k, fun _ _ g => (hk (g k le_rfl)).elim⟩
  by_cases c : (0 < D.a ∧ True) ∧ matrixCoeffEvalDef (aux_sym_6188 D.y) (D.N - (D.n + 1)) D.e (aux_sym_3187 D.G)
  swap
  · exact ⟨0, fun _ a _ b => (c ⟨a, b⟩).elim⟩
  obtain ⟨K, _, _, _, z, F, aux_sym_5223, top, aux_sym_8653, aux_sym_3431, mod⟩ := aux_sym_3205.aux_decl_44 o gi aux_sym_7356 D h c.2
  obtain ⟨p, m', τ, π, g, aux_sym_5436, h_step_47251, ga, aux_sym_8806⟩ := fib _ _ _ _ _ _ K F {Set.range z} c.1.1 aux_sym_3389 aux_sym_3431 (Set.finite_singleton _)
    fun T q O _ l => mod O (Set.mem_singleton_iff.1 q ▸ l)
  obtain ⟨m, f, aux_sym_1305, fr⟩ := aux_sym_6746 K p m' _ τ π (IntermediateField.fg_def.2 ⟨_, Set.finite_range z, top⟩)
    (Set.finite_singleton _) (fun T q => by rw [q]; exact ⟨Set.finite_range z, top⟩) aux_sym_5436 h_step_47251 aux_sym_8806
  obtain ⟨k, l, u, v⟩ := ((eventually_ge_atTop p).and ((fg.2.2.2 _ K p m z τ f top aux_sym_5436 aux_sym_1305 fun O q => by
    simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O q).and
      (aux_sym_3205.aux_sym_8187 o e.sized top ga))).exists
  refine ⟨k, fun E _ _ _ => ⟨p, l, algebraMap K ℂ ∘ τ, ?_⟩⟩
  rw [aux_sym_5223, aux_sym_8653]
  exact ⟨((e.transfer _ K ℂ _ E k p z).2 _).2 ⟨τ, rfl, u E⟩, v⟩

theorem aux_sym_1114 (k : computableDef_20) (cm : computableDef_113) (cn : E.numberFieldFinrankIdealDef_22) (up : W.idealDef_22) (la : W.AuxNs263) (aux_sym_2268 : F.AuxNs5742)
    (sz : E.numberFieldFinrankIdealDef_31 fun _ _ _ => True) : AuxNs4344.AuxNs403 := by
  obtain ⟨c, hc, h⟩ := NumberFieldMvpolyNs7.aux_sym_7862 cn sz
  obtain ⟨U, hU, h'⟩ := W.aux_sym_5378.aux_sym_7862 up
  obtain ⟨g, x, m, l⟩ := cm (fun σ => c σ + (2 * σ * σ + 4)) ((k _ _).2 hc ((k _ _).2 ((k _ _).2
    ((k _ _).2 (Computable.const 2) Computable.id).2.1 Computable.id).2.1 (Computable.const 4)).1).1
  exact ⟨fun σ => g (σ + U σ) + U σ, ((k _ _).2 (x.comp ((k _ _).2 Computable.id hU).1) hU).1, fun a b a0 =>
    F.aux_lem_31102 la aux_sym_2268 (h' a b _ _ (h a b (fun N d _ => N + d + a + b) _ a0 fun N d r => ⟨le_rfl, trivial, le_rfl⟩)
      fun N d r r1 => ⟨N + d + a + b, by omega, le_add_self.trans (Nat.lt_pow_self (by omega)).le,
        Nat.pow_le_pow_right (by omega) (((l _).trans (m (by omega))).trans le_self_add)⟩)⟩

theorem aux_lem_29332 (o : AuxStruct3) (e : AuxStruct338) (f : LogStruct8) (q : E.AuxStruct97) (h_step_50397 : auxDef_7465) (h_step_1777 : aux_sym_7646.matrixDef_3) (h_step_32692 : submoduleDef_39)
    (fg : auxDef_3309) (fib : intermediateFieldAlgHomCoeffDef) (aux_sym_6746 : auxDef_6560) (ch : numberFieldFinrankLogDef_19) (up : W.idealDef_22) (la : W.AuxNs263) (aux_sym_2268 : F.AuxNs5742) :
    AuxNs4344.AuxNs403 :=
  have h_step_11862 := q.fld_1722 o e
  have h_step_49246 := q.fld_825 o e
  have h_step_35459 := q.conductor o e h_step_11862 h_step_49246
  have h_step_48224 := q.level o e h_step_35459
  have h_step_42772 := q.aux_sym_710 o e
  have h_step_44681 := q.fld_473 o e
  have h_step_53044 := q.fld_2000 o e
  have h_step_47996 := q.fld_2834 o e h_step_50397 h_step_48224 h_step_42772 h_step_44681 h_step_53044
  have h_step_6910 := q.fld_2266 o e h_step_11862
  have h_step_13818 := q.fld_2471 o e
  have h_step_512 := q.fld_1970 o e
  have h_step_27254 := q.fld_1913 o e
  have h_step_3411 := q.fld_889 f
  have h_step_44755 := q.fld_251 f
  have h_step_45471 := q.fld_2326 f h_step_44755
  have h_step_36909 := q.fld_212 f h_step_3411 h_step_44755
  have h_step_13348 := q.fld_716 f h_step_3411 h_step_44755
  have h_step_17331 := q.fld_856 f h_step_3411 h_step_44755 h_step_45471 h_step_36909 h_step_13348
  have h_step_12347 := q.fld_1342 f h_step_3411 h_step_44755 h_step_45471
  have h_step_20112 := q.fld_1355 f h_step_3411 h_step_44755
  have h_step_45940 := q.fld_2199 f h_step_3411 h_step_44755 h_step_45471
  have h_step_46771 := q.search f
  have h_step_56081 := q.fld_885 f h_step_3411 h_step_44755 h_step_45471
  have h_step_17446 := q.fld_1354 f h_step_3411 h_step_44755 h_step_17331 h_step_20112
  have h_step_21716 := q.fld_185 o e
  have h_step_27851 := q.fld_665 o e h_step_47996 h_step_27254
  have h_step_33102 := h_step_46771 _ h_step_56081 h_step_21716
  have h_step_47517 := h_step_46771 _ h_step_17446 h_step_27851
  have h_step_15548 := q.fld_465 o e
  have h_step_4002 := q.fld_871 o e h_step_15548
  have h_step_21132 := q.aux_sym_7090 o e
  have h_step_34833 := q.fld_638 o e h_step_6910 h_step_4002 h_step_21132
  have h_step_15437 := q.fld_1976 o e
  have h_step_43249 := q.fld_1561 o e h_step_1777
  have h_step_25478 := q.fld_2862 o e h_step_32692 h_step_43249
  have h_step_9307 := q.fld_1993 o e h_step_33102
  have h_step_37693 := q.fld_1974 o e h_step_47996 h_step_47517
  have h_step_39468 := q.fld_390 o e h_step_512 h_step_37693
  have h_step_20787 := q.fld_133 o e
  have h_step_11343 := q.fld_1727 o e h_step_9307 h_step_39468 h_step_20787
  have h_step_38874 := q.fld_358 o e
  have h_step_19388 := q.fld_2836 o e h_step_38874
  have h_step_34954 := q.fld_610 o e
  aux_sym_1114 e.fld_1204 (q.fld_1437 o e) h_step_34954 up la aux_sym_2268 (h_step_19388 _ (fun _ _ => monotone_const) (aux_sym_8214 o e h_step_25478
    (aux_sym_843 o e h_step_13818 h_step_47996 h_step_34833 h_step_15437 ch (h_step_46771 _ (aux_sym_6762 f h_step_17331 h_step_12347 h_step_45940)
      (all o e h_step_47996 h_step_13818 fg fib aux_sym_6746))) h_step_11343))

end aux_sym_7646.K.aux_sym_9993
