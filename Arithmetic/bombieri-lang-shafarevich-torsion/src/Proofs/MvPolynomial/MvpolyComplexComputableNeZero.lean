import Proofs.MvPolynomial.MvpolyComplexComputableDefs
set_option autoImplicit false

noncomputable section
open aux_sym_4970.AuxStruct245 MvPolynomial
namespace aux_sym_7646.E.AuxNs716
open Nat.Partrec.Code in
theorem aux_sym_338 {E : ℕ → ℕ → ℕ} (h : Computable₂ E) : ∃ R : ℕ → ℕ → ℕ, Primrec₂ R ∧ ∀ σ k, (∀ n, R n (σ.pair k) ≠ 0 → R n (σ.pair k) - 1 = E σ k) ∧ ∃ n, R n (σ.pair k) ≠ 0 := by
  obtain ⟨c, e⟩ := exists_code.1 (Partrec.nat_iff.1 (h.comp (Computable.fst.comp Computable.unpair) (Computable.snd.comp Computable.unpair)).partrec)
  have m : ∀ x σ k, x ∈ c.eval (σ.pair k) ↔ x = E σ k := fun x σ k => by
    rw [e]
    exact Part.mem_some_iff.trans (by simp only [Nat.unpair_pair])
  refine ⟨fun n b => Encodable.encode (evaln n c b), Primrec.encode.comp (primrec_evaln.comp ((Primrec.fst.pair (Primrec.const c)).pair Primrec.snd)), fun σ k => ⟨fun n z => ?_, ?_⟩⟩
  · rcases (evaln n c (σ.pair k)).eq_none_or_eq_some with q | ⟨x, q⟩
    exacts [absurd (congrArg Encodable.encode q) z, (congrArg (Encodable.encode · - 1) q).trans ((m x σ k).1 (evaln_sound q))]
  · obtain ⟨n, q⟩ := evaln_complete.1 ((m _ σ k).2 rfl)
    exact ⟨n, (congrArg Encodable.encode (q : evaln n c (σ.pair k) = some (E σ k))).trans_ne (Nat.succ_ne_zero _)⟩
def aux_decl_53 : ℕ → ℕ → ℕ
  | 0, c => c.unpair.1
  | i + 1, c => aux_decl_53 i c.unpair.2
theorem aux_decl_28 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
theorem aux_sym_8753 : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
theorem aux_sym_5460 : ∀ i, Primrec (aux_decl_53 i)
  | 0 => aux_decl_28
  | i + 1 => (aux_sym_5460 i).comp aux_sym_8753
theorem aux_sym_293 (n : ℕ) : ∃ B, Primrec B ∧ ∀ (σ : ℕ) (v : ℕ → ℕ), (∀ i, v i ≤ σ) → ∃ c ≤ B σ, ∀ i < n, aux_decl_53 i c = v i := by
  induction n with
  | zero => exact ⟨_, .const 0, fun _ _ _ => ⟨0, le_rfl, fun i l => absurd l i.not_lt_zero⟩⟩
  | succ n ih =>
    obtain ⟨B, p, h⟩ := ih
    have q : Primrec fun σ => σ + B σ + 1 := Primrec.succ.comp (Primrec.nat_add.comp .id p)
    refine ⟨_, Primrec.nat_mul.comp q q, fun σ v l => ?_⟩
    obtain ⟨c, a, b⟩ := h σ (fun i => v (i + 1)) fun i => l _
    have : max (v 0) c + 1 ≤ σ + B σ + 1 := by have := l 0; omega
    refine ⟨(v 0).pair c, (Nat.pair_lt_max_add_one_sq _ _).le.trans ((sq _).trans_le (Nat.mul_le_mul this this)), ?_⟩
    rintro (_ | i) l
    · rw [aux_decl_53, Nat.unpair_pair]
    · rw [aux_decl_53, Nat.unpair_pair]
      exact b i (by omega)
theorem up {Γ : AuxStruct232} {ι κ : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] [∀ a, aux_decl_845 (κ a)] {v : ∀ a, ι a} (h : AuxStruct54 Γ v) : AuxStruct54 (Γ.aux_sym_9982 κ) fun z => v z.1 :=
  h.elim fun f h => ⟨fun e => f e.unpair.1, h.1.comp aux_decl_28, fun z => (h.2 z.1).trans (congrArg (fun p : ℕ × ℕ => f p.1) (Nat.unpair_pair _ _).symm)⟩
theorem computable_le_lem_5 (L : ComplexComputableStruct) (K : AuxStruct41) (aux_sym_2551 : complexComputableDef_2) (Q : (ℕ → ℕ) → (ℕ → ℂ) → ℕ → ℕ → Prop)
    (aux_sym_6762 : ∀ (Γ : AuxStruct232) (v : Γ.α → ℕ → ℕ) k E, (∀ i, aux_sym_4937 Γ (v · i)) → aux_sym_4937 Γ k → aux_sym_4937 Γ E → aux_sym_4950 Γ fun a => Q (v a) (Γ.arr a) (k a) (E a)) (co : ∀ v t, ∃ k, ∀ E, Q v t k E)
    {E : ℕ → ℕ → ℕ} (hE : Computable₂ E) (n : ℕ) : ∃ G, Computable G ∧ ∀ (σ : ℕ) (v : ℕ → ℕ), (∀ i, v i ≤ σ) → ∃ v' : ℕ → ℕ, (∀ i < n, v' i = v i) ∧ ∀ t, ∃ k ≤ G σ, Q v' t k (E (v' 0) k) := by
  obtain ⟨R, aux_sym_4631, hR⟩ := aux_sym_338 hE
  obtain ⟨B, pB, hB⟩ := aux_sym_293 n
  have aux_sym_6544 := fun u v a b => (K.num.1 (((top L).aux_sym_9982 fun _ => ℕ).aux_sym_9982 fun _ => ℕ) u v a b).1
  have c : aux_sym_4937 (((top L).aux_sym_9982 fun _ => ℕ).aux_sym_9982 fun _ => ℕ) fun w => w.1.1.1 := up (up (K.num.2.2.2.1 (top L)))
  have m : aux_sym_4937 (((top L).aux_sym_9982 fun _ => ℕ).aux_sym_9982 fun _ => ℕ) fun w => w.2 := (K.mor ((top L).aux_sym_9982 fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have p : Primrec₂ fun c m : ℕ => R m.unpair.1 ((aux_decl_53 0 c).pair m.unpair.2) := aux_sym_4631.comp (aux_decl_28.comp .snd) (Primrec₂.natPair.comp ((aux_sym_5460 0).comp .fst) (aux_sym_8753.comp .snd))
  have r := aux_sym_6544 _ _ c m _ p
  have f := aux_sym_6762 (((top L).aux_sym_9982 fun _ => ℕ).aux_sym_9982 fun _ => ℕ) (fun w i => aux_decl_53 i w.1.1.1) _ _ (fun i => aux_sym_6544 _ _ c c (fun x _ => aux_decl_53 i x) ((aux_sym_5460 i).comp .fst)) (aux_sym_6544 _ _ m m (fun x _ => x.unpair.2) (aux_sym_8753.comp .fst))
    (aux_sym_6544 _ _ r r (fun x _ => x - 1) (Primrec.nat_sub.comp .fst (.const 1)))
  have z := (K.aux_sym_8004.1 _ _ (fun _ => True) (K.aux_sym_8004.2.1 _ _ ((K.num.1 _ _ _ r (aux_sym_6544 _ _ r r (fun _ _ => 0) (.const 0))).2.2.2 _ Primrec.eq))).1
  have g := (K.bdd ((top L).aux_sym_9982 fun _ => ℕ) (fun _ => Unit) (K.aux_sym_7902 _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (K.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z m => R m.unpair.1 ((aux_decl_53 0 z.1.1).pair m.unpair.2) ≠ 0 ∧ Q (aux_decl_53 · z.1.1) z.1.2 m.unpair.2 (R m.unpair.1 ((aux_decl_53 0 z.1.1).pair m.unpair.2) - 1)) ((K.aux_sym_8004.1 _ _ _ z).2 f)
  obtain ⟨G, cG, h⟩ := aux_sym_2551 L (fun a M => ∃ m ≤ M, R m.unpair.1 ((aux_decl_53 0 a.1).pair m.unpair.2) ≠ 0 ∧ Q (aux_decl_53 · a.1) a.2 m.unpair.2 (R m.unpair.1 ((aux_decl_53 0 a.1).pair m.unpair.2) - 1)) B pB g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, by
      obtain ⟨k, q⟩ := co (aux_decl_53 · a.1) a.2
      obtain ⟨j, w⟩ := (hR (aux_decl_53 0 a.1) k).2
      exact ⟨_, j.pair k, le_rfl, by rw [Nat.unpair_pair]; exact ⟨w, q _⟩⟩⟩
  refine ⟨G, cG, fun σ v l => ?_⟩
  obtain ⟨x, a, b⟩ := hB σ v l
  refine ⟨(aux_decl_53 · x), b, fun t => ?_⟩
  obtain ⟨j, l, w, q⟩ := h σ (x, t) a
  rw [(hR _ _).1 _ w] at q
  exact ⟨_, j.unpair_right_le.trans l, q⟩
abbrev I (σ s N T : ℕ) := (Fin (s + 1) × (Fin σ → Option (Fin N))) ⊕ Fin T ⊕ Fin N × Fin N
def aux_sym_3555 (σ s N T : ℕ) (t : ℕ → ℂ) (i : I σ s N T) : ℂ := t (aux_decl_845.cd i)
theorem aux_lem_579 (K : AuxStruct41) (Γ : AuxStruct232) (σ s N T : Γ.α → ℕ) (hσ : aux_sym_4937 Γ σ) (hN : aux_sym_4937 Γ N) :
    (aux_sym_3715 (Γ.aux_sym_9982 fun a => Fin (s a + 1)) fun z => aux_decl_339 fun w => aux_sym_3555 (σ z.1) (s z.1) (N z.1) (T z.1) (Γ.arr z.1) (.inl (z.2, w))) ∧
      (aux_sym_3583 Γ fun a i => aux_sym_3555 (σ a) (s a) (N a) (T a) (Γ.arr a) (.inr (.inl i))) ∧ aux_sym_3583 Γ fun a u => aux_sym_3555 (σ a) (s a) (N a) (T a) (Γ.arr a) (.inr (.inr u)) := by
  have l : ∀ {Δ : AuxStruct232} {ι : Δ.α → Type} [∀ a, aux_decl_845 (ι a)] {v : ∀ a, ι a}, AuxStruct54 Δ v → ∀ (κ : Δ.α → Type) [∀ a, aux_decl_845 (κ a)],
      (AuxStruct54 Δ fun a => (.inl (v a) : ι a ⊕ κ a)) ∧ AuxStruct54 Δ fun a => (.inr (v a) : κ a ⊕ ι a) :=
    fun h κ _ => have q := ((K.aux_sym_7902 _ _ κ 0).2.2.2.2.2.2.1 _ h).2; ⟨q.1, q.2.1⟩
  have p : ∀ {Δ : AuxStruct232} {ι κ : Δ.α → Type} [∀ a, aux_decl_845 (ι a)] [∀ a, aux_decl_845 (κ a)] {v : ∀ a, ι a} {w : ∀ a, κ a}, AuxStruct54 Δ w → AuxStruct54 Δ v → AuxStruct54 Δ fun a => (v a, w a) :=
    fun h h' => ((K.aux_sym_7902 _ _ _ 0).2.2.2.2.1 _).2 ⟨h', h⟩
  have t : ∀ (Δ : AuxStruct232) (ι : Δ.α → Type) [∀ a, aux_decl_845 (ι a)] (v : ∀ a, ι a), AuxStruct54 Δ v → aux_sym_2464 Δ fun a => Δ.arr a (aux_decl_845.cd (v a)) := fun Δ ι _ v h => K.aux_sym_8752.2.2.1 Δ (fun a => aux_decl_845.cd (v a)) h
  refine ⟨((K.aux_sym_5331 (Γ.aux_sym_9982 fun a => Fin (s a + 1)) (fun z => Fin (N z.1)) ((K.aux_sym_7902 _ (fun _ => Unit) (fun _ => Unit) _).2.1 (up hN))).1 (fun z => σ z.1) (up hσ)).2.1 _ ?_, ?_, ?_⟩
  · have a := (K.mor (Γ.aux_sym_9982 fun a => Fin (s a + 1)) fun z => Fin (σ z.1) → Option (Fin (N z.1))).2.2.2.1
    have b := p a (up (K.mor Γ fun a => Fin (s a + 1)).2.2.2.1)
    exact (t _ _ _ (l b fun w => Fin (T w.1.1) ⊕ Fin (N w.1.1) × Fin (N w.1.1)).1 :)
  · have a := (l (K.mor Γ fun a => Fin (T a)).2.2.2.1 fun w => Fin (N w.1) × Fin (N w.1)).1
    exact (t _ _ _ (l a fun w => Fin (s w.1 + 1) × (Fin (σ w.1) → Option (Fin (N w.1)))).2 :)
  · have a := (l (K.mor Γ fun a => Fin (N a) × Fin (N a)).2.2.2.1 fun w => Fin (T w.1)).2
    exact (t _ _ _ (l a fun w => Fin (s w.1 + 1) × (Fin (σ w.1) → Option (Fin (N w.1)))).2 :)
theorem aux_sym_1139 (L : ComplexComputableStruct) (K : AuxStruct41) {σ s N T : ℕ} (G : Fin (s + 1) → MvPolynomial (Fin N) ℂ) (h : ∀ j, (G j).totalDegree ≤ σ) (y : Fin T → ℂ) (g : Fin N → Fin N → ℂ) :
    ∃ t, G = (fun j => aux_decl_339 fun w => aux_sym_3555 σ s N T t (.inl (j, w))) ∧ y = (fun i => aux_sym_3555 σ s N T t (.inr (.inl i))) ∧ g = fun i j => aux_sym_3555 σ s N T t (.inr (.inr (i, j))) := by
  have n : ∀ c : ℕ, aux_sym_4937 (top L) fun _ => c := fun c => ⟨_, .const c, fun _ => rfl⟩
  choose c e using fun j => (((K.aux_sym_5331 (top L) (fun _ => Fin N) ((K.aux_sym_7902 _ (fun _ => Unit) (fun _ => Unit) _).2.1 (n N))).1 _ (n σ)).1 (0, 0) (G j)).1 (h j)
  have q : ∀ x : I σ s N T → ℂ, aux_sym_3555 σ s N T (Function.extend aux_decl_845.cd x 0) = x := fun x => funext fun i => aux_decl_845.inj.extend_apply x 0 i
  refine ⟨Function.extend aux_decl_845.cd (Sum.elim (fun p => c p.1 p.2) (Sum.elim y fun u => g u.1 u.2) : I σ s N T → ℂ) 0, ?_⟩
  rw [q]
  exact ⟨funext e, rfl, rfl⟩
end aux_sym_7646.E.AuxNs716
