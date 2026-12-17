import Proofs.NumberField.NumberFieldMvpolyMatrixEq16
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe5
import Proofs.MvPolynomial.MvpolyPolyMatrixEqZero2
set_option autoImplicit false

open MvPolynomial Matrix aux_sym_3085.P.AuxNs4449 in
open aux_sym_10583 (aux_sym_407 aux_decl_372 aux_sym_349) in
open AuxNs5267 (aux_sym_387) in
theorem aux_sym_3085.P.aux_sym_6075 (aux_sym_8482 : AuxNs3345.auxDef_9567) (he : aux_sym_3085.auxDef_260) (hk : aux_sym_3085.aux_sym_7685) (ql : aux_sym_3085.AuxNs300) (mod : aux_sym_3085.auxDef_229) (aux_sym_3716 : aux_sym_3085.auxDef_10684) : aux_sym_3085.numberFieldMatrixFinrankDef_19 := by
  intro ι T D _ _ _ k R β x ξ τ m g k₁ _ F κ ω h_step_53225 aux_sym_9203 hF dg aux_sym_9054 lo
  classical
  obtain ⟨L, G, E, -⟩ := mod ι T D k R β x ξ τ m
  obtain ⟨aux_sym_10135, up⟩ := aux_sym_3716 ι T D k R β x ξ τ m L G E
  obtain ⟨l1, -, aux_sym_1247⟩ := m.le
  obtain ⟨M, hM⟩ : ∃ M, Fintype.card ι = M + 1 := ⟨Fintype.card ι - 1, by omega⟩
  have n1 : 1 ≤ M := by omega
  have aux_sym_6544 : M + 4 ≤ κ := by omega
  have aux_sym_1186 : β ≤ κ := by omega
  have aux_sym_9071 : 2 ≤ κ := by omega
  obtain ⟨ε⟩ : Nonempty (ι ≃ Fin (M + 1)) := ⟨Fintype.equivFinOfCardEq hM⟩
  obtain ⟨A, hA⟩ : ∃ A : (ι → Q) ≃ₗ[Q] Fin (M + 1) → Q, ∀ v, A v = g v ∘ ε.symm := ⟨g.trans (LinearEquiv.funCongrLeft Q Q ε.symm), fun _ => rfl⟩
  have hh : ∀ z : Fin (M + 1) → Q, aux_decl_372 z = ht z := fun z =>
    (aux_sym_10583.aux_eq_lem_7967 (aux_sym_349.gen z) fun i => ⟨z i, aux_sym_349.aux_sym_6336 z i⟩).trans (he _ _ (algebraMap (aux_sym_349.gen z).F Q) fun i => ⟨z i, aux_sym_349.aux_sym_6336 z i⟩).symm
  obtain ⟨F', f1, f2, aux_sym_2616⟩ := aux_sym_10990 ε (y := fun a => g (x a)) aux_sym_9203 hF
  simp only [← hA] at f2
  replace f2 : ∀ a, ∃ c' ≠ (0 : Q), ∀ c : Q, aux_sym_387 F' (c • A (x a)) = (c ^ 4 * c') • A (x (2 • a)) := f2
  have aux_sym_3129 : ∀ a, A (x a) ≠ 0 := fun a => A.map_ne_zero_iff.2 (E.aux_sym_8728.ne a)
  obtain ⟨p1, p2, aux_sym_838⟩ := aux_sym_5331 A m.aux_sym_5331
  obtain ⟨I, hI, v⟩ : ∃ I : Ideal (AuxNs5267.AuxStruct153 M Q), aux_sym_10583.Hom I ∧ ∀ P, P ∈ I ↔ AuxNs6466 (A ∘ x) P :=
    ⟨AuxNs5267.aux_sym_22.aux_sym_7754 (Set.range (A ∘ x)), AuxNs5267.aux_sym_22.aux_mem_lem_219 _, fun P => AuxNs5267.aux_sym_22.aux_iff_lem_205.trans Set.forall_mem_range⟩
  have aux_sym_9003 : ∀ a (c : Q), I ≤ aux_sym_407 Q (c • A (x a)) := fun a c P b => (v P).1 b a c
  have aux_sym_6212 : ∀ z, (∀ P ∈ I, P.totalDegree ≤ κ → eval z P = 0) → ∃ a, ∃ c : Q, z = c • A (x a) := fun z h =>
    aux_sym_23 A m.cut 0 z fun P a b => h P ((v P).2 a) (b.totalDegree_le.trans aux_sym_1186)
  have aux_sym_2337 : ∀ z, I ≤ aux_sym_407 Q z → ∃ a, ∃ c : Q, z = c • A (x a) := fun z h => aux_sym_6212 z fun P a _ => h a
  have li : ∀ P ∈ I, P.IsHomogeneous 1 → P = 0 := fun P a => p2 P ((v P).1 a)
  have pr : I.IsPrime := ⟨fun t => X_ne_zero 0 (li _ (t.ge trivial) (isHomogeneous_X _ _)), fun a => by simp only [v] at a ⊢; exact p1 _ _ a⟩
  obtain ⟨d, d0, aux_sym_3558⟩ := aux_lem_5060 hI n1 li fun P a => (v P).2 fun z c => a _ (aux_sym_9003 z c)
  have nd : ∀ z : AuxNs6005.auxDef_7064 M, I ≤ aux_sym_407 Q z → aux_sym_387 F' z = 0 → z = 0 := fun z h u => by
    obtain ⟨a, c, rfl⟩ := aux_sym_2337 z h
    obtain ⟨c', c0, e⟩ := f2 a
    rw [e, smul_eq_zero, mul_eq_zero] at u
    rw [(pow_eq_zero_iff four_ne_zero).1 ((u.resolve_right (aux_sym_3129 _)).resolve_right c0), zero_smul]
  obtain ⟨S, rfl, rfl⟩ : ∃ S : AuxNs3345.aux_sym_9860 M d 4, S.I = I ∧ S.F = F' := ⟨⟨by decide, d0, I, pr, hI, aux_sym_3558, F', f1, fun P a => (v _).2 fun z c => by
    obtain ⟨c', -, e⟩ := f2 z
    exact (aeval_bind₁ (c • A (x z)) F' P).trans ((congrArg (aeval · P) (e c)).trans (aux_sym_9003 _ _ a)), nd⟩, rfl, rfl⟩
  have aux_sym_4537 : S.aux_sym_9930 := ⟨li, fun L _ _ x φ V hx t _ b _ a m => by
    obtain ⟨n, c, c1, c2⟩ := aux_sym_3085.P.AuxNs4449.sum_eq_zero_lem_2 (b a m)
    obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff _ _ _).1 (t.ge (IntermediateField.mem_top (x := a)))
    by_cases aux_sym_9284 : aeval x Q = 0
    · rw [aux_sym_9284, div_zero]; exact zero_mem _
    obtain ⟨T, t1, t2⟩ := aux_sym_838 P Q n c (fun u => aux_sym_9284 (hx.ge ((v Q).2 u))) c1 ((v _).1 (hx.le (by
      rw [aux_sym_407, RingHom.mem_ker, ← zero_mul (aeval x Q ^ n), ← c2, add_mul, Finset.sum_mul, ← mul_pow, div_mul_cancel₀ _ aux_sym_9284]
      simp only [map_add, map_pow, map_sum, map_mul]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [← pow_mul_pow_sub (aeval x Q) i.2.le, mul_assoc (aeval x (c i)) ((_ / _) ^ _), ← mul_assoc ((_ / _) ^ i.1), ← mul_pow,
        div_mul_cancel₀ _ aux_sym_9284, ← mul_assoc])))
    rw [(div_eq_iff aux_sym_9284).2 (show _ = aeval x T * _ by simpa [sub_eq_zero] using RingHom.mem_ker.1 (hx.ge ((v _).2 t2)))]
    exact AuxNs5267.AuxNs223.submodule_aeval_mem_of_mvpoly_lem t1 x⟩
  let π : AuxNs3345.AuxNs51 := ⟨⟨k₁, inferInstance⟩, ω, AuxNs4449.aux_sym_62 k₁ dg⟩
  have H := @aux_sym_8482 π M d 4 κ S aux_sym_9071
  generalize ack 7 κ = B at H aux_sym_9054 lo ⊢
  have s : ∀ a {c : Q}, c ≠ 0 → ∀ l : ℕ, AuxNs3345.aux_sym_9112 (aux_sym_387 S.F) 4 l (c • A (x a)) ↔ l * aux_sym_7115 (ht ∘ x) a ≤ ω := fun a c c0 l => by
    rw [← aux_sym_120 A hk ql aux_sym_10135 up f2 a c0 l ω]
    exact exists_congr fun C => forall_congr' fun n => (congrArg (fun t => (l : ℝ) * t ≤ ω * (4 : ℕ) ^ n + C) (hh _)).to_iff
  have pt : ∀ a (l : ℕ), aux_sym_9773 k₁ (g (x a)) → l * aux_sym_7115 (ht ∘ x) a ≤ ω → ∃ c ≠ (0 : Q), c • A (x a) ∈ S.P l := fun a l ⟨y, hy, c, c0, e⟩ h =>
    ⟨c⁻¹, inv_ne_zero c0, smul_ne_zero (inv_ne_zero c0) (aux_sym_3129 a), aux_sym_9003 _ _, fun j => ⟨⟨_, hy (ε.symm j)⟩, by
      rw [hA, e]
      exact inv_mul_cancel_left₀ c0 _⟩, (s a (inv_ne_zero c0) l).2 h⟩
  obtain ⟨u, u0, hu⟩ := H ⟨aux_sym_6544, fun z h => by obtain ⟨a, c, rfl⟩ := aux_sym_6212 z h; exact aux_sym_9003 a c, fun z a => ⟨1, by
      rw [one_smul]
      exact ⟨mt (nd z a.2.1) a.1, AuxNs5267.aux_sym_9861.aux_lem_21274 S.maps a.2.1, fun j => ⟨⟨_, aux_sym_2616 z (fun i => (a.2.2.1 i).elim fun q e => e ▸ q.2) j⟩, rfl⟩, AuxNs3345.aux_sym_9112.aux_sym_256⟩⟩,
    fun P ⟨a, e, b, c⟩ => by
      by_contra! n
      have sc : ∀ (t : Q) z, eval (t • z) P = t ^ e * eval z P := fun t z => AuxNs5267.aux_sym_22.aux_eq_lem_10476 c t z
      refine a ((v P).2 fun z t => (sc t _).trans (mul_eq_zero_of_right _ (den A E.aux_sym_8728.ne aux_sym_9054 b c (fun w o => ?_) z)))
      obtain ⟨t, t0, h⟩ := pt w B o.1 o.2
      exact (mul_eq_zero.1 ((sc t _).symm.trans (n _ h))).resolve_left (pow_ne_zero _ t0), dg⟩ aux_sym_4537 fun z a => by
    obtain ⟨b, c, rfl⟩ := aux_sym_2337 z a.2.1
    have c0 := left_ne_zero_of_smul a.1
    rw [one_mulVec, aux_sym_10583.aux_eq_lem_2850 _ c0, hh, hA, AuxNs4449.aux_sym_152 hk]
    exact lo b (by simpa only [Nat.cast_one, one_mul] using (s b c0 1).1 a.2.2.2)
  obtain ⟨g', hg⟩ := aux_decl_16 A hk ε u0
  refine ⟨g', fun a o h => ?_⟩
  obtain ⟨c, c0, w⟩ := pt a 1 o (by rwa [Nat.cast_one, one_mul])
  rw [hg _ c c0, ← hh]
  exact hu _ w
