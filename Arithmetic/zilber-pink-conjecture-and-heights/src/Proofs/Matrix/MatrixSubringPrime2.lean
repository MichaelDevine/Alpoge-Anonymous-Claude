import Proofs.Valuation.ValuationPadicMatrix
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixRingHomPrime2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix36
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix AuxStruct54
section
variable {n l : ℕ} {H : aux_sym_7836.AuxNs4060 n l} {Λ : aux_sym_5566.AuxStruct24 l}
end
section
variable {p n : ℕ} (e : Loc p)
variable {e} {g g' : aux_sym_5046 n e.K}
end
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D C p} {P : aux_sym_3628 e}
omit [Fact p.Prime] in
theorem aux_lem_16202 (grp : coprimeDef_27) (red : auxDef_6625) (aux_sym_847 : auxDef_715) (aux_sym_2177 : ringHomDef_84) (aux_sym_8571 : auxDef_13442) : auxDef_14024 := fun D C g aux_sym_10991 => by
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
