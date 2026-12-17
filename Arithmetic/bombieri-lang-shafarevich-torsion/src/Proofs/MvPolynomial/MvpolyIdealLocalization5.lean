import Proofs.MvPolynomial.MvpolyComplexEval7
import Proofs.MvPolynomial.MvpolyComplexComputable3
import Proofs.Measure.MeasurableMeasureIntegral9

set_option autoImplicit false
noncomputable section
namespace aux_sym_9710.AuxNs2720
open MvPolynomial Filter AuxNs5946 aux_sym_10601.A aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9
open AuxNs891.MeasurableMeasureNs61 (aux_sym_5085 aux_sym_4529 aux_sym_5701)
open aux_sym_4970 (aux_sym_8737 complexEvalDef_4 idealComplexEventuallyDef_2)
section
variable {ι κ α : Type}
def aux_sym_9224 (n : ℕ) (T : Set (κ → ℂ)) (x : κ → ℂ) : Prop := (∃ A : aux_sym_360 κ, A.totalDegree ≤ n ∧ (∀ y ∈ T, eval y A = 0) ∧ eval x A ≠ 0) ∨ ∃ S, aux_sym_8737 n T S ∧ (∃ y, y ∈ S) ∧ aux_sym_4970.auxDef_5201 n (insert x S)

theorem snd (aux_sym_9101 : complexEvalDef_4) [Fintype κ] {c : ℕ} {T : Set (κ → ℂ)} (h : ∀ x, ∃ n ≤ c, aux_sym_9224 n T x) : aux_sym_5701 c T := by
  intro x hx P hP
  obtain ⟨n, l, ⟨A, a, b, d⟩ | ⟨S, ⟨B, -, e⟩, ⟨y, hy⟩, i⟩⟩ := h x
  · exact (d (hx A (a.trans l) b)).elim
  · by_contra o
    have s : S ⊆ T := fun z hz => (e.le hz).1
    have : y = x := funext fun k => by
      rcases (aux_sym_9101 _ n _ i).2 P (X k - C (x k)) (by
        rintro z (rfl | hz)
        · simp
        · simp [hP z (s hz)]) with u | u
      · exact (o (u x (.inl rfl))).elim
      · simpa [sub_eq_zero] using u y (.inr hy)
    exact o (this ▸ hP y (s hy))

theorem aux_lem_24538 (P : Ideal (aux_sym_360 ι)) [P.IsPrime] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (y : ι → Ω), aux_sym_10583.aux_sym_407 ℂ y = P := by
  let f : aux_sym_360 ι →ₐ[ℂ] FractionRing (aux_sym_360 ι ⧸ P) := (IsScalarTower.toAlgHom ℂ _ _).comp (Ideal.Quotient.mkₐ ℂ P)
  refine ⟨_, inferInstance, inferInstance, f ∘ X, Ideal.ext fun g => ?_⟩
  rw [aux_sym_10583.aux_sym_407, ← aeval_unique f, RingHom.mem_ker]
  exact (IsFractionRing.to_map_eq_zero_iff (R := aux_sym_360 ι ⧸ P) (x := Ideal.Quotient.mk P g)).trans Ideal.Quotient.eq_zero_iff_mem

def aux_sym_2308 : Prop := ∀ (κ : Type) [Fintype κ] (U Z : Set (κ → ℂ)), aux_sym_223 U Z → ∀ᶠ b in atTop, aux_sym_8737 b U Z
theorem aux_sym_7045 (dom : AuxNs3028) (aux_sym_1460 : idealComplexEventuallyDef_2) (cs : aux_sym_2308) [Fintype ι] [Fintype κ] (π : κ → ι) (q : α → aux_sym_360 ι) (w : aux_sym_360 ι) (x : κ → ℂ) : ∀ᶠ n in atTop, aux_sym_9224 n ((· ∘ π) '' aux_sym_4529 q w) x := by
  by_cases h : x ∈ aux_sym_5085 ((· ∘ π) '' aux_sym_4529 q w)
  swap
  · simp only [aux_sym_5085, Set.mem_ofPred_eq, not_forall] at h
    obtain ⟨A, a, b⟩ := h
    exact (eventually_ge_atTop A.totalDegree).mono fun n l => .inl ⟨A, l, a, b⟩
  let M : Submonoid (aux_sym_360 ι) := ⟨⟨{F | ∃ f : aux_sym_360 κ, eval x f ≠ 0 ∧ ∀ y ∈ aux_sym_4529 q w, eval y F = 0 → eval (y ∘ π) f = 0}, fun ⟨f, a, b⟩ ⟨g, c, d⟩ =>
    ⟨f * g, by simp [a, c], fun y hy o => by
      rw [map_mul, mul_eq_zero] at o ⊢
      exact o.imp (b y hy) (d y hy)⟩⟩, 1, by simp, by simp⟩
  obtain ⟨P, hP, l, aux_sym_8253⟩ := Ideal.exists_le_prime_disjoint (vanishingIdeal ℂ (aux_sym_4529 q w)) M (Set.disjoint_left.2 fun F m ⟨f, a, b⟩ =>
    a (h f (by rintro _ ⟨y, hy, rfl⟩; exact b y hy (m y hy))))
  replace aux_sym_8253 := Set.disjoint_left.1 aux_sym_8253
  obtain ⟨Ω, _, _, y, rfl⟩ := aux_lem_24538 P
  have d := dom ι κ Ω y (fun k => X (π k)) 1 (by simp)
  have e1 : (fun x : ι → ℂ => (eval x (1 : aux_sym_360 ι))⁻¹ • ev (fun k => X (π k)) x) = (· ∘ π) := by funext x k; simp [ev]
  have e2 : (fun k => aeval y (X (π k) : aux_sym_360 ι) / aeval y (1 : aux_sym_360 ι)) = y ∘ π := by funext k; simp
  rw [e1, e2] at d
  have pp : (aux_sym_10583.aux_sym_407 ℂ (y ∘ π)).IsPrime := RingHom.ker_isPrime _
  have z : aux_sym_4529 q w ∈ gen (aux_sym_10583.aux_sym_407 ℂ y) := mem_iInf_of_mem w (mem_iInf_of_mem (fun m => aux_sym_8253 m ⟨1, by simp, fun u hu o => (hu.2 o).elim⟩) fun u hu =>
    ⟨fun a => hu.1 (l fun v aux_sym_6589 => aux_sym_6589.1 a), hu.2⟩)
  have s : {u ∈ (· ∘ π) '' aux_sym_4529 q w | ∀ A ∈ (aux_sym_10583.aux_sym_407 ℂ (y ∘ π) : Set (aux_sym_360 κ)), eval u A = 0} ∈ gen (aux_sym_10583.aux_sym_407 ℂ (y ∘ π)) :=
    inter_mem (d.2 ▸ image_mem_map z) (mem_iInf_of_mem 1 (mem_iInf_of_mem ((Ideal.ne_top_iff_one _).1 pp.1) fun u hu A m => hu.1 m))
  have nb : (gen (aux_sym_10583.aux_sym_407 ℂ (y ∘ π))).NeBot := d.2 ▸ d.1.map _
  refine ((cs κ _ _ ⟨_, rfl⟩).and (aux_sym_1460 κ _ _ pp ?_ (mem_of_superset s (Set.subset_insert x _)))).mono fun n o => .inr ⟨_, o.1, nb.nonempty_of_mem s, o.2⟩
  rintro u (rfl | hu) f m
  · by_contra o
    refine aux_sym_8253 (a := rename π f) ?_ ⟨f, o, fun v _ k => by rwa [eval_rename] at k⟩
    change aeval y (rename π f) = 0
    rw [aeval_rename]; exact m
  · exact hu.2 f m

theorem aux_sym_27 {c : ℕ} {ι' κ' : Type} (f : ι ↪ ι') (s : κ → κ') (e : κ' → κ) (h : Function.LeftInverse e s) (π : κ → ι) (q : α → aux_sym_360 ι) (w : aux_sym_360 ι)
    (b : aux_sym_5701 c ((· ∘ (f ∘ π ∘ e)) '' aux_sym_4529 (fun a => rename f (q a)) (rename f w))) : aux_sym_5701 c ((· ∘ π) '' aux_sym_4529 q w) := by
  have m : ∀ z, z ∈ aux_sym_4529 (fun a => rename f (q a)) (rename f w) ↔ z ∘ f ∈ aux_sym_4529 q w := fun z => by simp only [aux_sym_4529, Set.mem_ofPred_eq, eval_rename]
  have k : ∀ u : κ → ℂ, (u ∘ e) ∘ s = u := fun u => funext fun j => congrArg u (h j)
  intro x hx P hP
  have := b (x ∘ e) (fun A l o => by
    rw [← eval_rename]
    refine hx _ ((totalDegree_rename_le _ _).trans l) ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ : ∃ z : ι' → ℂ, z ∘ f = y := ⟨_, Function.extend_comp f.injective y 0⟩
    rw [eval_rename]
    exact o _ ⟨z, (m z).2 hy, rfl⟩) (rename s P) (by
    rintro _ ⟨z, hz, rfl⟩
    rw [eval_rename]
    exact hP _ ⟨_, (m z).1 hz, (k _).symm⟩)
  rwa [eval_rename, k] at this
end

abbrev aux_sym_7815 (n : ℕ) := Fin n → Option (Fin n)
abbrev aux_sym_6957 (n : ℕ) := aux_sym_7815 n × aux_sym_7815 n ⊕ aux_sym_7815 n ⊕ Fin n
def aux_sym_7788 {n : ℕ} (v : aux_sym_6957 n → ℂ) (π : Fin n → Fin n) : Set (Fin n → ℂ) := (· ∘ π) '' aux_sym_4529 (fun w => aux_decl_339 fun w' => v (.inl (w, w'))) (aux_decl_339 ((v ∘ .inr) ∘ .inl))
def aux_sym_8690 {n : ℕ} (b : ℕ) (v : aux_sym_6957 n → ℂ) : Prop := ∀ π, aux_sym_9224 b (aux_sym_7788 v π) ((v ∘ .inr) ∘ .inr)
section
variable (K : AuxStruct41) (E : aux_sym_4970.AuxNs378.auxDef_5456) {Γ : AuxStruct232} {N n : Γ.α → ℕ}
include K
theorem aux_sym_3610 (hN : aux_sym_4937 Γ N) {v : ∀ a, aux_sym_6957 (N a) → ℂ} (aux_sym_6589 : aux_sym_3583 Γ v) {π : ∀ a, Fin (N a) → Fin (N a)} (hπ : AuxStruct54 Γ π) : AuxStruct23 Γ fun a => aux_sym_7788 (v a) (π a) := by
  have t := aux_sym_7006 K hN
  have aux_sym_8043 : aux_sym_6522 Γ fun a => aux_sym_7815 (N a) := ((K.aux_sym_7902 Γ _ (fun _ => Unit) N).2.2.1 ((K.aux_sym_7902 Γ _ (fun _ => Unit) N).2.2.1 t).1).2.1 hN
  have w := aux_sym_5312 K Γ fun a => Fin (N a)
  have aux_sym_3055 := aux_lem_409 K (Γ.aux_sym_5049 fun a => Fin (N a)) fun z => Fin (N z.1)
  have d := (K.aux_sym_7902 ((Γ.aux_sym_5049 fun a => Fin (N a)).aux_sym_9982 fun z => Fin (N z.1)) (fun z => Fin (N z.1.1)) (fun _ => Unit) fun z => N z.1.1).2.2.2.2.2.1 _ _ (aux_sym_2382 K aux_sym_3055 (aux_sym_2382 K w hπ :) :)
    (aux_decl_434 K (Γ.aux_sym_5049 fun a => Fin (N a)) fun z => Fin (N z.1))
  have φ : aux_sym_3583 (Γ.aux_sym_5049 fun a => Fin (N a)) fun z => z.2 ∘ π z.1 := (aux_sym_2443 K aux_sym_3055 (aux_decl_40 K Γ fun a => Fin (N a)) d :)
  have u := aux_lem_409 K Γ fun a => aux_sym_7815 (N a)
  have u1 := aux_lem_409 K (Γ.aux_sym_9982 fun a => aux_sym_7815 (N a)) fun z => aux_sym_7815 (N z.1)
  have c : aux_sym_3583 (Γ.aux_sym_9982 fun a => aux_sym_7815 (N a)) fun z w' => v z.1 (.inl (z.2, w')) :=
    (aux_sym_2443 K u1 (aux_sym_1632 K u (aux_sym_4970.MvpolyComplexNs3.aux_sym_2124 K aux_sym_6589 :) :) (aux_sym_2935 K (aux_sym_2382 K u1 (aux_decl_434 K Γ fun a => aux_sym_7815 (N a)) :) (aux_decl_434 K (Γ.aux_sym_9982 fun a => aux_sym_7815 (N a)) fun z => aux_sym_7815 (N z.1)) :) :)
  have q : aux_sym_4970.MvpolyComplexNs3.aux_sym_7729 Γ fun a w => aux_decl_339 fun w' => v a (.inl (w, w')) := ((K.aux_sym_5331 _ _ (aux_sym_9633 K u t :)).1 _ (aux_sym_2382 K u hN :)).2.1 _ c
  have r := ((K.aux_sym_5331 _ _ t).1 _ hN).2.1 _ (aux_sym_4970.MvpolyComplexNs3.aux_sym_2124 K (aux_sym_4970.MvpolyComplexNs3.aux_sym_379 K aux_sym_6589 :) :)
  have s : AuxStruct23 Γ fun a => aux_sym_4529 (fun w => aux_decl_339 fun w' => v a (.inl (w, w'))) (aux_decl_339 ((v a ∘ .inr) ∘ .inl)) :=
    (aux_sym_5420 K (aux_lem_13111 K (aux_sym_9633 K w aux_sym_8043 :) (eq K (aux_sym_4970.MvpolyComplexNs3.aux_sym_8264 K t q :) (aux_decl_148 K _))) (aux_lem_440 K (eq K r.2 (aux_decl_148 K _))) :)
  exact aux_sym_4970.MvpolyComplexNs11.aux_sym_6690 K t t (φ := fun a x => x ∘ π a) s φ
include E
theorem aux_sym_5426 {κ : Γ.α → Type} [∀ a, aux_decl_845 (κ a)] [∀ a, Fintype (κ a)] (t : aux_sym_6522 Γ κ) (hn : aux_sym_4937 Γ n) {T : ∀ a, Set (κ a → ℂ)} (hT : AuxStruct23 Γ T) {x : ∀ a, κ a → ℂ} (hx : aux_sym_3583 Γ x) :
    aux_sym_4950 Γ fun a => aux_sym_9224 (n a) (T a) (x a) := by
  refine aux_lem_6434 K (aux_sym_4970.MvpolyComplexNs3.aux_sym_8751 K t E hn (fun a A => (∀ y ∈ T a, eval y A = 0) ∧ eval (x a) A ≠ 0) fun Δ σ m A hA => ?_)
    ((E K Γ κ t n hn).2.2 T (fun a S => (∃ y, y ∈ S) ∧ aux_sym_4970.auxDef_5201 (n a) (insert (x a) S)) hT fun Δ σ m S hS => ?_)
  · have t' := aux_sym_9633 K m t
    exact (aux_sym_5420 K (of_complex_lem_592 K t' (aux_decl_375 K (pS K m hT :) (eq K hA.2 (aux_decl_148 K _)))) (aux_lem_440 K (eq K (aux_sym_1783 K t' hA (aux_sym_1632 K m hx :) :) (aux_decl_148 K _))) :)
  · have t' := aux_sym_9633 K m t
    have w := aux_sym_5312 K Δ fun b => κ (σ b)
    have s : AuxStruct23 Δ fun b => insert (x (σ b)) (S b) := (aux_lem_6434 K (aux_lem_8938 K (aux_sym_9633 K w t' :) (aux_decl_40 K Δ fun b => κ (σ b)) (aux_sym_1632 K w (aux_sym_1632 K m hx :) :) :) hS :)
    exact (aux_sym_5420 K (aux_decl_794 K t' hS) (aux_sym_4970.MvpolyComplexNs3.aux_sym_4779 K t' E (aux_sym_2382 K m hn :) s) :)
theorem aux_sym_3082 (hN : aux_sym_4937 Γ N) (hn : aux_sym_4937 Γ n) {v : ∀ a, aux_sym_6957 (N a) → ℂ} (aux_sym_6589 : aux_sym_3583 Γ v) : aux_sym_4950 Γ fun a => aux_sym_8690 (n a) (v a) := by
  have t := aux_sym_7006 K hN
  have u := aux_lem_409 K Γ fun a => Fin (N a) → Fin (N a)
  have v' := aux_sym_1632 K u aux_sym_6589
  exact (aux_lem_13111 K (((K.aux_sym_7902 Γ _ (fun _ => Unit) N).2.2.1 t).2.1 hN) (aux_sym_5426 K E (aux_sym_9633 K u t :) (aux_sym_2382 K u hn :) (aux_sym_3610 K (aux_sym_2382 K u hN :) v' (aux_decl_434 K Γ fun a => Fin (N a) → Fin (N a)) :)
    (aux_sym_4970.MvpolyComplexNs3.aux_sym_379 K (aux_sym_4970.MvpolyComplexNs3.aux_sym_379 K v' :) :) :) :)

theorem computable_le_lem_5 (L : ComplexComputableStruct) (dom : AuxNs3028) (aux_sym_9101 : complexEvalDef_4) (aux_sym_1460 : idealComplexEventuallyDef_2) (cs : aux_sym_2308) : ∃ g : ℕ → ℕ, Computable g ∧ ∀ n c, g n ≤ c → ∀ (α : Type) (π : Fin n → Fin n) (q : α → aux_sym_360 (Fin n)) w,
    (∀ a, (q a).totalDegree ≤ n) → w.totalDegree ≤ n → aux_sym_5701 c ((· ∘ π) '' aux_sym_4529 q w) := by
  have hN : aux_sym_4937 (top L) fun a => a.1 := K.num.2.2.2.1 (top L)
  have aux_sym_6589 : aux_sym_3583 (top L) fun a (i : aux_sym_6957 a.1) => a.2 (aux_decl_845.cd i) := K.aux_sym_8752.2.2.1 ((top L).aux_sym_9982 fun a => aux_sym_6957 a.1) (fun z => aux_decl_845.cd z.2) (aux_decl_434 K (top L) fun a => aux_sym_6957 a.1)
  have u := aux_lem_409 K (top L) fun _ => ℕ
  have f : aux_sym_4950 ((top L).aux_sym_9982 fun _ => ℕ) fun z => aux_sym_8690 z.2 (z.1.2 ∘ (aux_decl_845.cd : aux_sym_6957 z.1.1 → ℕ)) := (aux_sym_3082 K E (aux_sym_2382 K u hN :) (aux_decl_434 K (top L) fun _ => ℕ) (aux_sym_1632 K u aux_sym_6589 :) :)
  obtain ⟨P, hP, e⟩ := f
  replace e : ∀ (k : ℕ) (t : ℕ → ℂ) (b : ℕ), aux_sym_8690 b (t ∘ (aux_decl_845.cd : aux_sym_6957 k → ℕ)) ↔ P (k.pair b) t := fun k t b => e ⟨(k, t), b⟩
  have aux_sym_3836 : ∀ (k : ℕ) (v : aux_sym_6957 k → ℂ), ∃ b, aux_sym_8690 b v := fun k v => (eventually_all.2 fun π : Fin k → Fin k =>
    (aux_sym_7045 dom aux_sym_1460 cs π _ _ _ : ∀ᶠ b in atTop, aux_sym_9224 b (aux_sym_7788 v π) ((v ∘ .inr) ∘ .inr))).exists
  obtain ⟨g, hg, h⟩ := L.search P hP fun k t => (aux_sym_3836 k _).imp fun b => (e k t b).1
  refine ⟨g, hg, fun n c l α π q w hq hw => snd aux_sym_9101 fun x => ?_⟩
  have p := (K.aux_sym_5331 (top L) (fun a => Fin a.1) (aux_sym_7006 K hN)).1 _ hN
  obtain ⟨c', rfl⟩ : ∃ c' : aux_sym_7815 n → ℂ, w = aux_decl_339 c' := (p.1 (n, 0) w).1 hw
  obtain ⟨d, hd⟩ : ∃ d : aux_sym_7815 n × aux_sym_7815 n → ℂ, ∀ y, (∀ A ∈ Set.range q, eval y A = 0) ↔ ∀ w, eval y (aux_decl_339 fun w' => d (w, w')) = 0 := p.2.2 (n, 0) (Set.range q) (Set.forall_mem_range.2 hq)
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℂ, t ∘ (aux_decl_845.cd : aux_sym_6957 n → ℕ) = Sum.elim d (Sum.elim c' x) := ⟨_, Function.extend_comp aux_decl_845.inj _ 0⟩
  obtain ⟨b, l', o⟩ := h n t
  have o' := (e n t b).2 o π
  rw [ht] at o'
  have z : aux_sym_4529 q (aux_decl_339 c') = aux_sym_4529 (fun w => aux_decl_339 fun w' => d (w, w')) (aux_decl_339 c') := Set.ext fun y => and_congr_left fun _ =>
    (Set.forall_mem_range (p := fun A => eval y A = 0)).symm.trans (hd y)
  rw [z]
  exact ⟨b, l'.trans l, o'⟩

theorem all (L : ComplexComputableStruct) (dom : AuxNs3028) (aux_sym_9101 : complexEvalDef_4) (aux_sym_1460 : idealComplexEventuallyDef_2) (cs : aux_sym_2308) : ∃ g : ℕ → ℕ, Computable g ∧ ∀ (ι κ : Type) [Fintype ι] [Fintype κ] D c, g (Fintype.card ι + Fintype.card κ + D) ≤ c →
    ∀ (α : Type) (π : κ → ι) (q : α → aux_sym_360 ι) w, (∀ a, (q a).totalDegree ≤ D) → w.totalDegree ≤ D → aux_sym_5701 c ((· ∘ π) '' aux_sym_4529 q w) := by
  refine (computable_le_lem_5 K E L dom aux_sym_9101 aux_sym_1460 cs).imp fun g h => ⟨h.1, fun ι κ _ _ D c l α π q w hq hw => ?_⟩
  cases isEmpty_or_nonempty κ
  · exact fun x hx P hP => hx P (by rw [eq_C_of_isEmpty P, totalDegree_C]; exact c.zero_le) hP
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := Fin (Fintype.card ι + Fintype.card κ + D)) (by rw [Fintype.card_fin]; omega)
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := Fin (Fintype.card ι + Fintype.card κ + D)) (by rw [Fintype.card_fin]; omega)
  exact aux_sym_27 f s _ (Function.leftInverse_invFun s.injective) π q w (h.2 _ c l α _ _ _ (fun a => (totalDegree_rename_le _ _).trans ((hq a).trans le_add_self))
    ((totalDegree_rename_le _ _).trans (hw.trans le_add_self)))
end
end aux_sym_9710.AuxNs2720
