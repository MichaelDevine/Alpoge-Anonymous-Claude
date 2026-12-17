import Proofs.Derivation.DerivationMvpolyPolyEq42

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs693
open aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64 aux_sym_6671.AuxNs64.P aux_sym_6671.aux_sym_3000 MvPowerSeries IsLocalRing Matrix
open scoped Classical
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {Δ : Subgroup T.G} {x : T.X} {η : T.G} {p : ℕ} {f : T.R} {I : aux_sym_6119 m} {τ : aux_sym_2678 T}

theorem aux_sym_7523 (x : T.X) : ∃ ε, aux_sym_6279 x ε ∧ ∀ j f, T.aux_sym_235 j f → ε f = T.ev x f * j := ⟨.mk' (fun f => T.ev x ((T.aux_sym_9676 f).derivative.eval 1))
  fun f g => by simp, ⟨fun f g => by simp [eval_eq_lem_118, mul_comm, add_comm], fun a => by simp [Polynomial.algebraMap_apply]⟩,
  fun j f h => by simp [aux_eq_lem_15515 h, Polynomial.derivative_monomial]⟩
theorem aux_decl_876 (G : AuxStruct77 m V p) {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {s δ Φ φ} (aux_sym_4243 : AuxStruct302 p r x s δ Φ φ) (c : auxDef_1495 m V x I τ) {j : ℕ}
    (d : T.aux_sym_235 j f) (i : aux_sym_4592 V (τ f)) (z : V.valuation (T.ev x f) < 1) (n : ¬ ∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1) :
    ∃ i, ∀ v, aux_sym_6279 x v → (∀ b, v (m.z (I b)) ∈ V) → V.valuation (v f) < 1 → (∀ b, V.valuation (v (Φ i (m.z (I b)))) < 1) →
      ∀ b, V.valuation (v (m.z (I b))) < 1 := by
  obtain ⟨v, l, ⟨t1, t2⟩, aux_sym_9222⟩ := aux_sym_4243.tg
  obtain ⟨ε, e1, e2⟩ := aux_sym_7523 x
  obtain ⟨_, _, _, -, aux_sym_1573⟩ := G.2
  have aux_sym_6612 : ∀ a : V, residue V a = 0 ↔ V.valuation a.1 < 1 := fun a => (residue_eq_zero_iff a).trans (V.valuation_lt_one_iff a)
  have aux_sym_3994 : ∀ i, ε (m.z i) = T.ev x (m.z i) := fun i => by rw [e2 1 _ (m.aux_sym_7014 i), Nat.cast_one, mul_one]
  have aux_sym_3847 : ∀ j i, ε (Φ j (m.z i)) = T.ev x (m.z i) := fun j i => by
    rw [e2 1 _ fun t y => show T.ev (t • y) (Φ j _) = _ * T.ev y (Φ j _) by
      rw [(aux_sym_4243.pf j).pb, (aux_sym_4243.pf j).pb, T.aux_sym_1126, smul_smul, mul_comm (s j), mul_smul]
      exact m.aux_sym_7014 i t _, (aux_sym_4243.pf j).pb, (aux_sym_4243.fix.2 j).1, Nat.cast_one, mul_one]
  let w : Fin (T.n + 1) → T.R →+ ℂ := Fin.cons ε fun i => (v i).toAddMonoidHom
  have aux_sym_9569 : ∀ a, aux_sym_6279 x (w a) := Fin.cases e1 fun i => ⟨t1 i, fun a => show v i _ = 0 by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, show v i 1 = 0 by simpa using t1 i 1 1, smul_zero]⟩
  let M : Fin T.n → Matrix (Fin (T.n + 1)) (Fin (T.n + 1)) V := fun j b' b =>
    ⟨_, (of_ring_hom_lem_29 (aux_sym_4243.pf j) c ((aux_sym_4243.fix.2 j).1.symm ▸ aux_sym_4243.fix.1) (aux_sym_5491 m V (I b'))).1 (.single b 1)⟩
  have dt : ∀ u (h : aux_sym_6279 x u) (q : ∀ b, u (m.z (I b)) ∈ V) g (i : aux_sym_4592 V (τ g)), (residue V ∘ fun b => ⟨_, q b⟩) ⬝ᵥ
      (residue V ∘ fun b => ⟨_, i (.single b 1)⟩) = residue V ⟨u g, (aux_sym_4505 G c h i).1 q⟩ := fun u h q g i =>
    ((residue V).map_dotProduct _ _).symm.trans (congrArg _ (Subtype.ext ((map_sum V.subtype _ _).trans (aux_sym_1508 G c h g).symm)))
  have q0 : ∀ b, ε (m.z (I b)) ∈ V := fun b => (aux_sym_3994 _).symm ▸ c.1.1 _
  have aux_sym_3129 : ¬ V.valuation (ε (m.z (I 0))) < 1 := fun o => c.2.1.elim fun a u => u.2.not_lt (by
    rw [aux_sym_260, mul_left_comm, map_mul (T.ev x), ← aux_sym_3994]
    exact aux_lem_23811 o (m.aux_mem_lem_930 c.1.1 _ (mul_mem (m.aux_mem_lem_1651 V a) (aux_mem_lem_31 G I))))
  refine (aux_sym_378 V V.toSubring (residue V) (fun a => (aux_sym_6612 a).1) M (of fun b a => w a (m.z (I b))) (Ne.isUnit fun o => ?_)
    (fun j => Fin.cons 1 (l j)) (fun j => Matrix.ext fun b a => ?_) (fun _ => rfl) (fun j i o => (aux_sym_9222 j i).2.trans (if_neg o.symm))
    (fun j => ((aux_sym_9222 j j).2.trans (if_pos rfl)).trans_lt aux_sym_1573.aux_sym_4978.1) (y := residue V ∘ fun b => ⟨_, q0 b⟩)
    (η := residue V ∘ fun b => ⟨_, i (.single b 1)⟩) (fun o => aux_sym_3129 ((aux_sym_6612 _).1 (congrFun o 0))) (fun j => funext fun b =>
      (dotProduct_comm _ _).trans ((dt ε e1 q0 _ (of_ring_hom_lem_29 (aux_sym_4243.pf j) c ((aux_sym_4243.fix.2 j).1.symm ▸ aux_sym_4243.fix.1) (aux_sym_5491 m V (I b))).1).trans
        (congrArg _ (Subtype.ext ((aux_sym_3847 j _).trans (aux_sym_3994 _).symm))))) (fun o => n fun b => (aux_sym_6612 _).1 (congrFun o b))
    ((dt ε e1 q0 f i).trans ((aux_sym_6612 _).2 ((congrArg _ (e2 j f d)).trans_lt (aux_lem_23811 z (natCast_mem V j)))))).imp fun j h u a q aux_sym_8407 aux_sym_6691 b =>
      (aux_sym_6612 ⟨_, q b⟩).1 (congrFun (h _ ((dt u a q f i).trans ((aux_sym_6612 _).2 aux_sym_8407)) (funext fun b => (dotProduct_comm _ _).trans
        ((dt u a q _ (of_ring_hom_lem_29 (aux_sym_4243.pf j) c ((aux_sym_4243.fix.2 j).1.symm ▸ aux_sym_4243.fix.1) (aux_sym_5491 m V (I b))).1).trans ((aux_sym_6612 _).2 (aux_sym_6691 b))))) b)
  · obtain ⟨a, a0, a1⟩ := exists_mulVec_eq_zero_iff.2 o
    have k : ∀ g, ∑ i, a i * w i g = 0 := fun g => by
      simp only [aux_sym_1508 G c (aux_sym_9569 _) g, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun b _ => by
        simp only [← mul_assoc, ← Finset.sum_mul]
        exact mul_eq_zero_of_left ((dotProduct_comm a fun i => w i (m.z (I b))).trans (congrFun a1 b)) _
    have aux_sym_5336 := congrFun (t2 (a 0) (fun i => a i.succ) fun i => aux_sym_3994 i ▸ (Fin.sum_univ_succ _).symm.trans (k (m.z i)))
    have := k (m.z (I 0))
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (aux_sym_5336 i) _, add_zero] at this
    exact a0 (funext (Fin.cases ((mul_eq_zero.1 this).resolve_right fun o : ε _ = 0 => aux_sym_3129 (by rw [o, map_zero]; exact zero_lt_one)) aux_sym_5336))
  · rw [mul_diagonal, mul_apply]
    refine ((Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (aux_sym_1508 G c (aux_sym_9569 a) (Φ j (m.z (I b)))).symm).trans ?_
    exact Fin.cases ((aux_sym_3847 j _).trans ((mul_one _).trans (aux_sym_3994 _)).symm) (fun i => ((aux_sym_9222 j i).1 _).trans (mul_comm _ _)) a

variable (m V Δ x f) in
def aux_sym_5206 : Prop := f ∈ m.B V ⊥ ∧ (∀ y I τ, auxDef_1495 m V y I τ → aux_sym_4592 V (τ f)) ∧ AuxNs6466 V Δ x f
theorem aux_sym_5206.aux_sym_192 (aux_sym_9412 : auxDef_3965) (G : AuxStruct77 m V p) (aux_sym_4428 : aux_sym_7328 m V Δ) (h : aux_sym_5206 m V Δ x f) (a : η ∈ Δ) : aux_sym_5206 m V Δ x (T.ρ η f) :=
  ⟨((aux_sym_4428 η a).1.1 f).2 h.1, fun y I τ c => ((aux_sym_9412 T m V p G ((1 : ℂˣ) • η⁻¹ • y)).1 ((one_smul ℂˣ (η⁻¹ • y)).symm ▸ ((aux_sym_4428 _ (inv_mem a)).1.2 y).2 c.1)).elim
    fun _ ⟨_, c'⟩ => (aux_decl_49 G (fun x f => by rw [one_smul, aux_eq_lem_303]) c.2.2.1 c' ((aux_sym_4428 η a).2 y I τ c) f).1 (h.2.1 _ _ _ c'),
    fun γ b t u => by rw [aux_eq_lem_303, T.aux_sym_1126, ← mul_smul]; exact h.2.2 _ (mul_mem (inv_mem a) b) t u⟩
theorem aux_sym_752 (aux_sym_9412 : auxDef_3965) (aux_sym_4369 : idealRingHomDef_3) (eg : finsetDef_129) (G : AuxStruct77 m V p) (aux_sym_4428 : aux_sym_7328 m V Δ) (le : m.Γ ≤ Δ) (pt : m.aux_sym_3628 V x) (aux_sym_638 : m.AuxNs243 aux_sym_4014 x)
    (h : aux_sym_5206 m V Δ x f) (a : η ∈ Δ) (c : auxDef_1495 m V (η • x) I τ) {v} (d : aux_sym_6279 (η • x) v) (q : ∀ b, v (m.z (I b)) ∈ V)
    (z : ∀ g ∈ m.A V ⊤, AuxNs6466 V Δ x g → V.valuation (v g) < 1) : V.valuation (v f) < 1 := by
  have k := fun γ (b : γ ∈ m.Γ) => h.aux_sym_192 aux_sym_9412 G aux_sym_4428 (le b)
  obtain ⟨A, l, e, fx⟩ := eg T m V p G _ I τ c (aux_lem_31831 aux_sym_638 η) {f} fun g b γ o => Finset.mem_singleton.1 b ▸ (k γ o).2.1 _ _ _ c
  have l' : m.AuxNs34 A := ⟨l.1, l.2.1, l.2.2⟩
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939⟩ := aux_lt_lem_1281 G l e c.1 (aux_lem_31831 aux_sym_638 η)
  obtain ⟨_, _, _, -, aux_sym_1573⟩ := G.2
  have := m.aux_lem_28116 l.1
  have := Fintype.ofFinite (m.aux_sym_3717 A)
  have aux_sym_10569 : u * f ∈ m.B V A := mul_mem u1 (m.aux_sym_7997.2 ⟨fx f (Finset.mem_singleton_self f), (m.aux_sym_7997.1 h.1).2⟩)
  have s : ∀ γ ∈ m.Γ, V.valuation (T.ev (η • x) (T.ρ γ f) * v (T.ρ γ u)) < 1 := fun γ b => aux_lem_23811
    (one_smul ℂˣ (η • x) ▸ (k γ b).2.2 η a 1 (map_one _)) ((aux_sym_4505 G c d ((aux_sym_4369 T m V p G A l.1 l.2.1 e).1 _ _ _ c _ (l'.aux_sym_472 V b u1))).1 q)
  have := z _ (aux_sym_1573.aux_decl_130 (aux_sym_7180 (m := m) (m.aux_sym_7997.1 aux_sym_10569).1).1 (m.aux_sym_7997.1 (sum_mem fun g _ => l'.aux_sym_472 V g.out.2 aux_sym_10569)).2) fun γ b t o => by
    rw [map_sum]
    refine V.valuation.map_sum_lt one_ne_zero fun g _ => ?_
    rw [map_mul, map_mul, mul_comm]
    exact aux_lem_23811 ((k _ g.out.2).2.2 γ b t o) (aux_sym_6412.aux_mem_lem_769 (aux_sym_2531 o (((aux_sym_4428 γ b).1.2 x).2 pt)).1 (l'.aux_sym_472 V g.out.2 u1))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (QuotientGroup.mk 1)), aux_sym_249 (m.aux_sym_7997.1 aux_sym_10569).1, map_add, map_sum, map_mul, d.1] at this
  have := V.valuation.map_sub_lt (V.valuation.map_sub_lt this (V.valuation.map_sum_lt (s := Finset.univ.erase (QuotientGroup.mk 1 : m.aux_sym_3717 A))
    (f := fun g => v (T.ρ g.out.1 (u * f))) one_ne_zero fun g o => by
      rw [map_mul, d.1]
      exact V.valuation.map_add_lt (aux_lem_23811 (aux_sym_10939 _ g.out.2 fun b => (Finset.mem_erase.1 o).1 ((QuotientGroup.out_eq' g).symm.trans
        (QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using b)))) ((aux_sym_4505 G c d ((k _ g.out.2).2.1 _ _ _ c)).1 q))
        (s _ g.out.2))) (s 1 (one_mem _))
  simpa [aux_sym_8753] using this
theorem aux_sym_4978 (aux_sym_9412 : auxDef_3965) (aux_sym_4369 : idealRingHomDef_3) (eg : finsetDef_129) (G : AuxStruct77 m V p) (aux_sym_4428 : aux_sym_7328 m V Δ) (le : m.Γ ≤ Δ) (aux_sym_638 : m.AuxNs243 aux_sym_4014 x) (h : aux_sym_5206 m V Δ x f)
    (c : auxDef_1495 m V x I τ) {s δ Φ} (pb : aux_sym_5800 s δ Φ) (fx : s • δ • x = x) (j : ∀ v, aux_sym_6279 x v → (∀ b, v (m.z (I b)) ∈ V) → V.valuation (v f) < 1 →
      (∀ b, V.valuation (v (Φ (m.z (I b)))) < 1) → ∀ b, V.valuation (v (m.z (I b))) < 1) (a : η ∈ Δ) (a' : δ * η * δ⁻¹ ∈ Δ) {I' τ'}
    (c' : auxDef_1495 m V (η • x) I' τ') {v} (d : aux_sym_6279 (η • x) v) (q : ∀ b, v (m.z (I' b)) ∈ V)
    (z : ∀ g ∈ m.A V ⊤, AuxNs6466 V Δ x g → V.valuation (v g) < 1) (z' : ∀ i, V.valuation (v (Φ (m.z i))) < 1) (i : m.κ) :
    V.valuation (v (m.z i)) < 1 := by
  have d' := d.comp (T.ρ η) fun g => T.aux_sym_2867 η g x
  obtain ⟨I₂, τ₂, c₂⟩ := (aux_sym_9412 T m V p G _).1 (((aux_sym_4428 _ a').1.2 x).2 c.1)
  rw [← aux_eq_lem_28 η (m.z i)]
  refine (aux_sym_4505 G c d' ((aux_sym_4428 _ (inv_mem a)).2 _ _ _ c i)).2 (j _ d' (fun b => (aux_sym_4505 G c' d ((aux_sym_4428 η a).2 _ _ _ c' _)).1 q)
    (aux_sym_752 aux_sym_9412 aux_sym_4369 eg G aux_sym_4428 le c.1 aux_sym_638 (h.aux_sym_192 aux_sym_9412 G aux_sym_4428 a) a c' d q z) fun b => ?_)
  have := (aux_sym_4505 G c₂ (d.comp Φ fun g => (pb _ g).trans (by rw [aux_sym_1262 fx])) ((aux_sym_4428 _ a').2 _ _ _ c₂ (I b))).2 fun b => z' _
  exact (congrArg (V.valuation <| v ·) (show T.ρ η (Φ (m.z (I b))) = Φ (T.ρ (δ * η * δ⁻¹) (m.z (I b))) by
    rw [aux_eq_lem_7260 pb, show δ⁻¹ * (δ * η * δ⁻¹) * δ = η by group])).trans_lt this

end aux_sym_6671.AuxNs693
