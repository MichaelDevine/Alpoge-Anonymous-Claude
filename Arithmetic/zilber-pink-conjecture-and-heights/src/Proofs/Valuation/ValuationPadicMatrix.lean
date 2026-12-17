import Proofs.Polynomial.PolyMatrixDetEq50
import Proofs.MvPolynomial.MvpolyMatrixDetDefs12

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix AuxStruct54
section
variable {n l : ℕ} {H : aux_sym_7836.AuxNs4060 n l} {Λ : aux_sym_5566.AuxStruct24 l}
theorem aux_sym_10533 (σ : aux_sym_5566.Std H) (F : Type) [Field F] [CharZero F] : aux_sym_5566.AuxStruct77 H F :=
  σ.aux_sym_1573 le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
theorem aux_lem_26682 (σ : aux_sym_5566.Std H) {F : Type} [Field F] [CharZero F] {A : Subring F} {g : aux_sym_5046 n F} (h : g ∈ aux_sym_5566.G H Λ A) :
    g⁻¹ ∈ aux_sym_5566.G H Λ A ∧ g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 := by
  obtain ⟨g', a, b, c⟩ := (aux_sym_10533 σ F).aux_lem_3476 h
  rw [inv_eq_right_inv b]
  exact ⟨a, b, c⟩
theorem mem_of_ring_hom_lem_11 {R R' : Type} [CommRing R] [CommRing R'] (h2 : IsUnit (2 : R)) (φ : R →+* R') {A : Subring R} {A' : Subring R'}
    (hA : ∀ a ∈ A, φ a ∈ A') {g : aux_sym_5046 n R} (h : g ∈ aux_sym_5566.G H Λ A) : g.map φ ∈ aux_sym_5566.G H Λ A' :=
  (sup_le (aux_sym_5566.aux_sym_10381 fun ν u a b => Submonoid.mem_comap.2 ((aux_sym_5566.aux_sym_10593 φ ν u).symm ▸ aux_sym_5566.aux_lem_7219 (aux_sym_5566.aux_mem_lem_1549 ν (hA _ a) (hA _ b))))
    (aux_sym_5566.aux_sym_2393 fun i a b x c => Submonoid.mem_comap.2 ((aux_sym_5566.aux_sym_1708 φ h2 i x).symm ▸ aux_sym_5566.aux_mem_lem_2281 a b (hA _ c))) :
      aux_sym_5566.G H Λ A ≤ (aux_sym_5566.G H Λ A').comap φ.mapMatrix) h
end
section
variable {p n : ℕ} (e : Loc p)
def Loc.I (g : aux_sym_5046 n e.K) : Prop := ∀ i j, g i j ∈ e.W
def Loc.S (g : aux_sym_5046 n e.K) : Prop := ∀ i j, e.v.ν (g i j).1 < 1
variable {e} {g g' : aux_sym_5046 n e.K}
theorem Loc.I.mul (h : e.I g) (h' : e.I g') : e.I (g * g') := fun i j => sum_mem fun k _ => mul_mem (h i k) (h' k j)
theorem Loc.I.pow (h : e.I g) (k : ℕ) : e.I (g ^ k) := by
  induction k with
  | zero => exact fun i j => by rw [pow_zero, Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  | succ k ih => exact pow_succ g k ▸ ih.mul h
theorem Loc.S.i (h : e.S g) : e.I g := fun i j => (e.aux_sym_3482 _).2 (h i j).le
theorem Loc.S.mul (h : e.I g) (h' : e.S g') : e.S (g * g') := fun i j => e.aux_sym_117.1 (by
  rw [Matrix.mul_apply, AddSubmonoidClass.coe_finset_sum]
  refine Valuation.map_sum_lt _ one_ne_zero fun k _ => e.aux_sym_117.2 ?_
  rw [Subfield.coe_mul, map_mul]
  exact (mul_le_of_le_one_left (e.v.ν.nonneg _) ((e.aux_sym_3482 _).1 (h i k))).trans_lt (h' k j))
theorem Loc.aux_sym_344 (e : Loc p) {m : ℕ} (h : m.Coprime p) : e.v.ν m = 1 := by
  obtain ⟨_, j, hj⟩ := e.cp
  rw [hj, map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_eq_one_iff.2 h.symm]
theorem Loc.aux_sym_105 (e : Loc p) (h : 2 < p) : IsUnit (2 : e.W.toSubring) := by
  have : e.v.ν 2 = 1 := by exact_mod_cast e.aux_sym_344 ((Nat.coprime_primes Nat.prime_two e.v.hp.1).2 h.ne)
  exact IsUnit.of_mul_eq_one ⟨2⁻¹, (e.aux_sym_3482 _).2 (show e.v.ν 2⁻¹ ≤ 1 by rw [map_inv₀, this, inv_one])⟩
    (Subtype.ext (mul_inv_cancel₀ two_ne_zero))
theorem Loc.aux_sym_205 (e : Loc p) (n : ℕ) : ∃ f : aux_sym_5046 n e.K → Fin n × Fin n → Fin p, ∀ g g', e.I g → e.I g' → g.map e.σ = g →
    g'.map e.σ = g' → f g = f g' → e.S (g - g') := by
  haveI := Fact.mk e.v.hp.1
  have : ∀ a : e.K, ∃ r : Fin p, a ∈ e.W → e.σ a = a → e.w.V.valuation (a - (r : ℕ)) < 1 := fun a => by
    by_cases h : a ∈ e.W ∧ e.σ a = a
    · let π := IsLocalRing.residue e.w.V
      have z : ∀ x, π x = 0 ↔ e.w.V.valuation x < 1 := fun x =>
        (IsLocalRing.residue_eq_zero_iff x).trans (e.w.V.valuation_lt_one_iff x)
      haveI : CharP (IsLocalRing.ResidueField e.w.V) p := (CharP.charP_iff_prime_eq_zero e.v.hp.1).2
        ((map_natCast π p).symm.trans ((z p).2 e.w.lt))
      have h1 : π ⟨a, h.1⟩ ^ p = π ⟨a, h.1⟩ := by
        rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub, z]
        have := (e.v.fr a).2 ((e.aux_sym_3482 _).1 h.1)
        rw [← e.hK.1, h.2] at this
        exact e.aux_sym_117.2 this
      obtain ⟨r, hr⟩ : π ⟨a, h.1⟩ ∈ (ZMod.castHom dvd_rfl (IsLocalRing.ResidueField e.w.V)).fieldRange :=
        (bot_le : (⊥ : Subfield _) ≤ _) ((Subfield.mem_bot_iff_pow_eq_self _ p).2 h1)
      refine ⟨⟨r.val, r.val_lt⟩, fun _ _ => (z (⟨a, h.1⟩ - r.val)).1 ?_⟩
      rw [map_sub, map_natCast, ← hr, ZMod.castHom_apply, ZMod.natCast_val, sub_self]
    · exact ⟨⟨0, e.v.hp.1.pos⟩, fun a b => (h ⟨a, b⟩).elim⟩
  choose r hr using this
  refine ⟨fun g i => r (g i.1 i.2), fun g g' a a' b b' c i j => e.aux_sym_117.1 ?_⟩
  have h1 := hr _ (a i j) (congrFun (congrFun b i) j)
  rw [show r (g i j) = r (g' i j) from congrFun c (i, j)] at h1
  simpa using Valuation.map_sub_lt _ h1 (hr _ (a' i j) (congrFun (congrFun b' i) j))
end
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D C p} {P : aux_sym_3628 e}
theorem aux_eq_lem_12382 (η η') : (P.aux_decl_212 η).aux_decl_212 η' = P.aux_decl_212 (η * η') := congrArg (aux_sym_3628.mk P.y · P.E) (Matrix.mul_assoc _ _ _)
theorem aux_eq_lem_9541 : P.aux_decl_212 1 = P := congrArg (aux_sym_3628.mk P.y · P.E) (Matrix.mul_one _)
theorem aux_eq_lem_15775 (g g') : (P.aux_sym_53 g').aux_sym_53 g = P.aux_sym_53 (g * g') := congrArg (aux_sym_3628.mk P.y P.a) (by
  rw [Matrix.map_mul, Matrix.mul_assoc]; rfl)
theorem aux_eq_lem_13736 : P.aux_sym_53 1 = P := congrArg (aux_sym_3628.mk P.y P.a) (by rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul])
theorem aux_sym_6738.aux_decl_255 (aux_sym_6833 : E.AuxStruct65 D) {c x h} (a : aux_sym_6738 P c x h) (u : IsUnit h) {α : aux_sym_5046 D.n ℚ} (k : P.E * AuxNs6498.aux_decl_38 α = P.E) : α = 1 := by
  obtain ⟨-, -, Q, ⟨d, -, β, ⟨-, -, β', -, e1, -⟩, -, -, aux_sym_7858⟩, -, E₀, on, aux_sym_755⟩ := a
  have h1 : E₀ * AuxNs6498.aux_decl_38 (β * α - β) = 0 := by
    rw [← Matrix.one_mul E₀, ← nonsing_inv_mul h ((isUnit_iff_isUnit_det _).1 u), Matrix.mul_assoc _ h, ← aux_sym_755, Matrix.mul_assoc,
      show AuxNs6498.aux_decl_38 (β * α - β) = AuxNs6498.aux_decl_38 (β * α) - AuxNs6498.aux_decl_38 β from map_sub (Rat.castHom ℂ).mapMatrix _ _, aux_eq_lem_12289, Matrix.mul_sub,
      ← Matrix.mul_assoc Q.E, aux_sym_7858, k, sub_self, Matrix.mul_zero]
  have h2 : β * α - β = 0 := Matrix.ext fun i j => congrFun (aux_sym_6833 (fun i => (β * α - β) i j) fun y hy => funext fun k => by
    have := congrFun (((c.fr _ _ _ on).2.1.2.2.1 fun i => AuxNs6498.aux_decl_38 (β * α - β) i j).1 (funext fun i => congrFun (congrFun h1 i) j) y hy) k
    refine Complex.ofReal_injective (Eq.trans ?_ this)
    simp [aux_sym_905, ad, aux_sym_135, aux_sym_8218, mulVec, dotProduct, Matrix.sum_apply]) i
  rw [← Matrix.one_mul α, ← e1, Matrix.mul_assoc, sub_eq_zero.1 h2]

omit [Fact p.Prime] in
theorem aux_sym_138 (grp : auxDef_14198) (red : auxDef_12687) (aux_sym_847 : auxDef_996) (aux_sym_2177 : ringHomDef_156) (aux_sym_8571 : auxDef_13442) : auxDef_4220 := fun D C g aux_sym_10991 => by
  obtain ⟨c1, -, grp⟩ := grp D C g aux_sym_10991
  obtain ⟨c2, -, red⟩ := red D C g aux_sym_10991
  obtain ⟨aux_sym_10146, -, aux_sym_847⟩ := aux_sym_847 D C g aux_sym_10991
  obtain ⟨aux_sym_10046, -, aux_sym_2177⟩ := aux_sym_2177 D C g aux_sym_10991
  refine ⟨c1 + c2 + aux_sym_10146 + aux_sym_10046 + g.s.N * g.s.N + 2, by omega, fun p _ e eg hc P b γ ⟨_, ⟨h, hW, hu, _, m0⟩, _, h_step_28931, aux_sym_4629, _⟩ => ?_⟩
  have gi := ((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2
  obtain ⟨r1, r2, aux_sym_1252⟩ := red p e eg (by omega)
  obtain ⟨n1, aux_sym_6544⟩ := aux_sym_847 p e eg (by omega)
  replace aux_sym_2177 := aux_sym_2177 p e eg (by omega) 1
  subst eg
  rw [pow_one, pow_one] at aux_sym_2177
  have σ := e.hH.1
  have aux_sym_1850 : ∀ a ∈ e.aux_sym_6952, a * a⁻¹ = 1 := fun a h => mul_nonsing_inv a ((isUnit_iff_isUnit_det _).1 (gi a h).1)
  have ex : ∀ η ∈ e.aux_sym_6952, aux_sym_22 (P.aux_decl_212 η) P → ∃! j, j ∈ aux_sym_5566.G e.H ⊤ ⊤ ∧ aux_sym_7106 (P.aux_decl_212 η) (P.aux_sym_53 j) := fun η a r =>
    let ⟨_, m, _⟩ := (aux_sym_6544 _ _ _ m0).2.2.1 η a
    ((aux_sym_6544 _ _ _ m).2.2.2.2.1 _ _ _ m0).2 r
  have mu : ∀ {η j η' j'}, AuxStruct23 P η j → AuxStruct23 P η' j' → AuxStruct23 P (η * η') (j * j') := fun a a' => ⟨(gi _ a.1).2.2 _ a'.1,
    mul_mem a.2.1 a'.2.1, aux_eq_lem_12382 (P := P) _ _ ▸ aux_eq_lem_15775 (P := P) _ _ ▸
      (n1 _ _ ((n1 _ _ a.2.2).2.2.1 _ a'.1)).2.1 _ (.inl ((n1 _ _ a'.2.2).2.2.2.1 _))⟩
  have un : ∀ {η j j'}, AuxStruct23 P η j → AuxStruct23 P η j' → j = j' := fun a a' => (ex _ a.1 (a.2.2.1.aux_sym_288 P.E)).unique a.2 a'.2
  refine ⟨?_, fun η j s => ⟨fun η' j' s' => ⟨mu s s', fun k => un s (k ▸ s'), fun k => ?_⟩, fun k => ?_⟩,
    fun η a r => (ex η a ((r2 _ _).2 r).1).exists.imp fun _ h => ⟨a, h⟩⟩
  · obtain ⟨_, _, _, _, -, a, -, y', u, u', E, m, l, q⟩ := aux_sym_4629
    exact ⟨h_step_28931.1, y', u, u', E, m, l, ((r2 _ _).2 (((r2 _ _).2 (r1 _ a.2.1).1).2.1 _ (.inr ((r2 _ _).1 q)))).1⟩
  · subst k
    have h1 := (n1 _ _ ((n1 _ _ s.2.2).2.1 _ (.inl (n1 _ _ s'.2.2).1))).2.2.1 _ (gi _ s'.1).2.1
    rw [aux_eq_lem_12382, aux_eq_lem_12382, aux_sym_1850 _ s'.1, aux_eq_lem_9541] at h1
    obtain ⟨-, c, x, a, -⟩ := m0
    have u : IsUnit (h.map e.K.subtype) := hu.map e.K.subtype.mapMatrix
    have m := (gi _ s.1).2.2 _ (gi _ s'.1).2.1
    obtain ⟨c', x', h', a'⟩ := (aux_sym_1252 _ _ _ _ a).1 _ m
    obtain ⟨k, -, aux_sym_5336, aux_sym_5555⟩ := (aux_sym_1252 _ _ _ _ a).2.2.2.2 _ m _ _ _ a'
    have u' : IsUnit h' := isUnit_of_mul_isUnit_left (aux_sym_5555 ▸ u)
    obtain ⟨_, -, α, -, -, e1, e2⟩ := (n1 _ _ h1).2.2.2.2 _ _ _ _ _ _ a' a u' (by
      rwa [aux_sym_5555, ← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u'), Matrix.one_mul])
    rw [a.aux_decl_255 (aux_sym_8571 D _ aux_sym_10991 e.aux_sym_7269).1 u e2, aux_eq_lem_7028, Matrix.one_mul, show (P.aux_decl_212 _).a = P.a * _ from rfl, ‹P.a = 1›,
      Matrix.one_mul] at e1
    rw [← Matrix.one_mul η', e1, Matrix.mul_assoc, mul_eq_one_comm.1 (aux_sym_1850 _ s'.1), Matrix.mul_one]
  · have hγ := aux_mem_lem_2506 (e := e) h_step_28931
    obtain ⟨h', m, k₁, b₁, rfl⟩ := (aux_sym_6544 _ _ _ m0).2.2.1 η s.1
    obtain ⟨e1, k₂, b₂, e2⟩ := ((aux_sym_6544 _ _ _ m).2.2.2.2.1 _ _ _ ((aux_sym_6544 _ _ _ m0).2.2.2.1 j s.2.1)).1 s.2.2
    have aux_sym_2693 : j ∈ aux_sym_5566.G e.H ⊤ e.W.toSubring := by
      rw [← Matrix.mul_one j, ← (aux_lem_26682 σ hW).2.1, ← Matrix.mul_assoc, e2]
      exact mul_mem (mul_mem (mul_mem hW b₁) b₂) (aux_lem_26682 σ hW).1
    have h_step_14926 : j.map e.σ = j := by
      have h1 := ((((aux_sym_2177 _).2 _ (((aux_sym_2177 P).2 _ aux_sym_4629).2.1 η s.1)).1 _ _ (((aux_sym_2177 P).2 _ aux_sym_4629).2.2.1 j)).2.2 s.2.2)
      have h2 := (n1 _ _ h1).2.2.1 _ (gi _ hγ).2.1
      rw [aux_eq_lem_12382, aux_eq_lem_12382, ← Matrix.mul_assoc, ← k, Matrix.mul_assoc, aux_sym_1850 _ hγ, Matrix.mul_one,
        show ((P.aux_decl_212 γ).aux_sym_53 _).aux_decl_212 γ⁻¹ = ((P.aux_decl_212 γ).aux_decl_212 γ⁻¹).aux_sym_53 _ from rfl, aux_eq_lem_12382, aux_sym_1850 _ hγ, aux_eq_lem_9541] at h2
      exact un ⟨s.1, mem_of_ring_hom_lem_11 two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) s.2.1, h2⟩ s
    have aux_sym_9569 : ∀ m : ℕ, AuxStruct23 P (η ^ (m + 1)) (j ^ (m + 1)) := fun m => by
      induction m with
      | zero => rwa [zero_add, pow_one, pow_one]
      | succ m ih => rw [pow_succ, pow_succ j]; exact mu ih s
    have I : ∀ g ∈ aux_sym_5566.G e.H ⊤ e.W.toSubring, e.I g := fun g h => aux_sym_5566.aux_mem_lem_2079 (e.aux_sym_105 (by omega)) h
    obtain ⟨f, hf⟩ := e.aux_sym_205 e.s.N
    obtain ⟨i, i', ne, hi⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (p ^ (e.s.N * e.s.N) + 1) => f (j ^ i.1)) (by simp)
    wlog lt : i'.1 < i.1 generalizing i i'
    · exact this i' i ne.symm hi.symm (by have := Fin.val_ne_of_ne ne; omega)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt lt
    have h_step_18773 : ∀ m : ℕ, (j ^ m).map e.σ = j ^ m := fun m => (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) h_step_14926)
    have h3 := Loc.S.mul (I _ (aux_lem_26682 σ (pow_mem aux_sym_2693 i'.1)).1) (hf _ _ ((I j aux_sym_2693).pow _) ((I j aux_sym_2693).pow _) (h_step_18773 _) (h_step_18773 _) hi)
    rw [hm, add_assoc, pow_add, Matrix.mul_sub, ← Matrix.mul_assoc, (aux_lem_26682 σ (pow_mem aux_sym_2693 i'.1)).2.2, Matrix.one_mul] at h3
    refine ⟨aux_sym_2693, h_step_14926, ?_, m + 1, m.succ_pos, le_trans (show m + 1 ≤ p ^ (e.s.N * e.s.N) by have := i.2; omega) (Nat.pow_le_pow_right (by omega)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ 2))), aux_sym_9569 m, Commute.pow_left k _, fun a a' => ?_⟩
    · rw [h_step_14926] at e1
      exact ((congrArg (· * j) e1).trans (by rw [Matrix.mul_assoc, (aux_lem_26682 σ aux_sym_2693).2.2, Matrix.mul_one])).symm
    · rw [← pow_sub_one_mul a.pos.ne']
      exact Loc.S.mul (h3.i.pow _) h3 a a'

end aux_sym_6671.aux_sym_4504
