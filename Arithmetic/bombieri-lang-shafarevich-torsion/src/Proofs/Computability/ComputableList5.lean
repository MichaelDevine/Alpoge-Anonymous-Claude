import Proofs.Computability.ComputableListDefs
import Proofs.Topology.EventuallyFilterComputable
set_option autoImplicit false

namespace AuxNs1903.AuxNs988
open Classical
noncomputable section
variable {σ : Type} {aux_sym_10005 : σ → Type} [∀ s, Nonempty (aux_sym_10005 s)]

def aux_sym_238 {s : σ} (a : aux_sym_10005 s) : ∀ s, aux_sym_10005 s := Function.update (fun _ => Classical.ofNonempty) s a
theorem aux_eq_lem_5809 {s : σ} (a : aux_sym_10005 s) : aux_sym_238 a s = a := Function.update_self _ _ _
def aux_sym_5059 {s : σ} (F : (ℕ → ∀ s, aux_sym_10005 s) → aux_sym_10005 s) : aux_sym_9860 (∀ s, aux_sym_10005 s) := (fun w => aux_sym_238 (F w), fun _ _ => True)
omit [∀ s, Nonempty (aux_sym_10005 s)] in
def aux_sym_9080 {a b : σ} (r : aux_sym_10005 a → aux_sym_10005 b → Prop) : aux_sym_9860 (∀ s, aux_sym_10005 s) := (fun w => w 0, fun u v => r (u a) (v b))
theorem aux_eq_lem_10917 {D : ℕ → aux_sym_9860 (∀ s, aux_sym_10005 s)} {c : ℕ} {s : σ} {F : (ℕ → ∀ s, aux_sym_10005 s) → aux_sym_10005 s} (h : D c = aux_sym_5059 F) (B) (e : ℕ) :
    val D B (aux_decl_176 c e) s = F fun i => val D B (aux_decl_87 e i) := (congrFun (aux_eq_lem_10899 h B e) s).trans (aux_eq_lem_5809 _)
def aux_decl_410 (M : AuxNs3011 aux_sym_10005) : ∀ Γ : List σ, (ℕ → ∀ s, M.T s) → aux_sym_6649 M Γ
  | [], _ => ()
  | s :: Γ, w => (w 0 s, aux_decl_410 M Γ fun i => w (i + 1))
def auxDef_97 (c : aux_sym_9860 (∀ s, aux_sym_10005 s) → ℕ) (s : σ) : ℕ := c (aux_sym_9080 fun x y : aux_sym_10005 s => x = y)
def auxDef_409 {a b s : σ} (f : aux_sym_10005 a → aux_sym_10005 b → aux_sym_10005 s) : aux_sym_9860 (∀ s, aux_sym_10005 s) := aux_sym_5059 fun w => f (w 0 a) (w 1 b)
def aux_decl_651 (n x y : ℕ) : ℕ := aux_decl_176 n (Nat.pair x (Nat.pair y 0))
theorem aux_eq_lem_8022 {D : ℕ → aux_sym_9860 (∀ s, aux_sym_10005 s)} {c : ℕ} {a b s : σ} {f : aux_sym_10005 a → aux_sym_10005 b → aux_sym_10005 s} (h : D c = auxDef_409 f) (B) (x y : ℕ) :
    val D B (aux_decl_651 c x y) s = f (val D B x a) (val D B y b) := (aux_eq_lem_10917 h B _).trans (by simp)
def aux_sym_6412 (c : aux_sym_9860 (∀ s, aux_sym_10005 s) → ℕ) (t : ℕ → Prop) : AuxNs3011 aux_sym_10005 where
  T s := Quot fun x y => t (aux_sym_4839 (auxDef_97 c s) x y)
  ap f x y := Quot.mk _ (aux_decl_651 (c (auxDef_409 f)) x.out y.out)
  aux_sym_1771 a := Quot.mk _ (aux_decl_176 (c (aux_sym_5059 fun _ => a)) 0)
  aux_sym_1168 r x y := t (aux_sym_4839 (c (aux_sym_9080 r)) x.out y.out)
def mk (c : aux_sym_9860 (∀ s, aux_sym_10005 s) → ℕ) (t : ℕ → Prop) (x : ℕ) (s : σ) : (aux_sym_6412 c t).T s := Quot.mk _ x
def aux_sym_10280 (c : aux_sym_9860 (∀ s, aux_sym_10005 s) → ℕ) (t : ℕ → Prop) (Γ : List σ) (e : ℕ) : aux_sym_6649 (aux_sym_6412 c t) Γ := aux_decl_410 _ Γ fun i => mk c t (aux_decl_87 e i)
def aux_sym_5432 (D : ℕ → aux_sym_9860 (∀ s, aux_sym_10005 s)) (B : ∀ s, aux_sym_10005 s) (Γ : List σ) (e : ℕ) : aux_sym_6649 (aux_sym_5737 aux_sym_10005) Γ :=
  aux_decl_410 (aux_sym_5737 aux_sym_10005) Γ fun i => val D B (aux_decl_87 e i)
theorem aux_eq_lem_13523 (c : aux_sym_9860 (∀ s, aux_sym_10005 s) → ℕ) (t) (s Γ) (x e : ℕ) : aux_sym_10280 c t (s :: Γ) (Nat.pair x e) = (mk c t x s, aux_sym_10280 c t Γ e) := by
  show (mk c t (aux_decl_87 (Nat.pair x e) 0) s, aux_sym_10280 c t Γ (Nat.pair x e).unpair.2) = _
  rw [aux_eq_lem_659, Nat.unpair_pair]
omit [∀ s, Nonempty (aux_sym_10005 s)] in
theorem aux_eq_lem_3203 (D : ℕ → aux_sym_9860 (∀ s, aux_sym_10005 s)) (B) (s Γ) (x e : ℕ) : aux_sym_5432 D B (s :: Γ) (Nat.pair x e) = (val D B x s, aux_sym_5432 D B Γ e) := by
  show (val D B (aux_decl_87 (Nat.pair x e) 0) s, aux_sym_5432 D B Γ (Nat.pair x e).unpair.2) = _
  rw [aux_eq_lem_659, Nat.unpair_pair]

omit [∀ s, Nonempty (aux_sym_10005 s)] in
theorem aux_lem_33461 (s : σ) : AuxNs149 (U := ∀ s, aux_sym_10005 s) (fun _ _ => True) fun c D B => ∀ x y, aux_decl_513 D B (aux_sym_4839 (auxDef_97 c s) x y) ↔ val D B x s = val D B y s :=
  (AuxNs149.sym _).mono (fun _ _ h => h) fun _ _ B h => aux_iff_lem_99 h B

theorem aux_eq_lem_5514 {a b s : σ} (f : aux_sym_10005 a → aux_sym_10005 b → aux_sym_10005 s) :
    AuxNs149 (fun c t => ∀ x y, (aux_sym_6412 c t).ap f (mk c t x a) (mk c t y b) = mk c t (aux_decl_651 (c (auxDef_409 f)) x y) s)
      fun c D B => ∀ x y, val D B (aux_decl_651 (c (auxDef_409 f)) x y) s = f (val D B x a) (val D B y b) := by
  have p : ∀ n i j, Primrec fun e => aux_decl_651 n (aux_decl_87 e i) (aux_decl_87 e j) := fun n i j => computable_lem_729 n (computable_lem_732 (computable_lem_841 i) (computable_lem_841 j))
  refine ((((AuxNs149.sym (auxDef_409 f)).aux_decl_400 ((aux_lem_33461 a).aux_decl_400 ((aux_lem_33461 b).aux_decl_400 (aux_lem_33461 s)))).aux_sym_3354
    (fun c => (aux_sym_8606.aux_sym_4839 (auxDef_97 c a) (computable_lem_841 0) (computable_lem_841 1)).aux_lem_508 (aux_sym_8606.aux_sym_4839 (auxDef_97 c s) (p (c (auxDef_409 f)) 0 2) (p (c (auxDef_409 f)) 1 2)))
    fun c D B h e k => ?_).aux_sym_3354
    (fun c => (aux_sym_8606.aux_sym_4839 (auxDef_97 c b) (computable_lem_841 0) (computable_lem_841 1)).aux_lem_508 (aux_sym_8606.aux_sym_4839 (auxDef_97 c s) (p (c (auxDef_409 f)) 2 0) (p (c (auxDef_409 f)) 2 1)))
    fun c D B h e k => ?_).mono (fun c t h x y => ?_) fun c D B h => aux_eq_lem_8022 h.1 B
  · exact (h.2.2.2 _ _).2 (by rw [aux_eq_lem_8022 h.1, aux_eq_lem_8022 h.1, (h.2.1 _ _).1 k])
  · exact (h.2.2.2 _ _).2 (by rw [aux_eq_lem_8022 h.1, aux_eq_lem_8022 h.1, (h.2.2.1 _ _).1 k])
  · have h1 := aux_lem_17813 (A := fun x x' y => t (aux_sym_4839 (auxDef_97 c a) x x') → t (aux_sym_4839 (auxDef_97 c s) (aux_decl_651 (c (auxDef_409 f)) x y) (aux_decl_651 (c (auxDef_409 f)) x' y))) h.1.2
    have h2 := aux_lem_17813 (A := fun y y' x => t (aux_sym_4839 (auxDef_97 c b) y y') → t (aux_sym_4839 (auxDef_97 c s) (aux_decl_651 (c (auxDef_409 f)) x y) (aux_decl_651 (c (auxDef_409 f)) x y'))) h.2
    exact (aux_eq_lem_2183 (fun x => mk c t (aux_decl_651 (c (auxDef_409 f)) x (Quot.out (mk c t y b))) s) (fun x x' k => Quot.sound (h1 x x' _ k)) x).trans
      (aux_eq_lem_2183 (fun y => mk c t (aux_decl_651 (c (auxDef_409 f)) x y) s) (fun y y' k => Quot.sound (h2 y y' x k)) y)

theorem aux_iff_lem_73 {a b : σ} (r : aux_sym_10005 a → aux_sym_10005 b → Prop) :
    AuxNs149 (fun c t => ∀ x y, (aux_sym_6412 c t).aux_sym_1168 r (mk c t x a) (mk c t y b) ↔ t (aux_sym_4839 (c (aux_sym_9080 r)) x y))
      fun c D B => ∀ x y, aux_decl_513 D B (aux_sym_4839 (c (aux_sym_9080 r)) x y) ↔ r (val D B x a) (val D B y b) := by
  have p : ∀ n i j, aux_sym_8606 fun e t => t (aux_sym_4839 n (aux_decl_87 e i) (aux_decl_87 e j)) := fun n i j => .aux_sym_4839 n (computable_lem_841 i) (computable_lem_841 j)
  have q : AuxNs149 (U := ∀ s, aux_sym_10005 s) (fun _ _ => True) fun c D B => ∀ x y, aux_decl_513 D B (aux_sym_4839 (c (aux_sym_9080 r)) x y) ↔ r (val D B x a) (val D B y b) :=
    (AuxNs149.sym _).mono (fun _ _ h => h) fun _ _ B h => aux_iff_lem_99 h B
  refine (((q.aux_decl_400 ((aux_lem_33461 a).aux_decl_400 (aux_lem_33461 b))).aux_sym_3354
    (fun c => (p (auxDef_97 c a) 0 1).aux_lem_508 ((p (c (aux_sym_9080 r)) 0 2).iff (p (c (aux_sym_9080 r)) 1 2))) fun c D B h e k => ?_).aux_sym_3354
    (fun c => (p (auxDef_97 c b) 0 1).aux_lem_508 ((p (c (aux_sym_9080 r)) 2 0).iff (p (c (aux_sym_9080 r)) 2 1))) fun c D B h e k => ?_).mono
    (fun c t h x y => ?_) fun c D B h => h.1
  · exact (h.1 _ _).trans (Iff.trans (by rw [(h.2.1 _ _).1 k]) (h.1 _ _).symm)
  · exact (h.1 _ _).trans (Iff.trans (by rw [(h.2.2 _ _).1 k]) (h.1 _ _).symm)
  · have h1 := aux_lem_17813 (A := fun x x' y => t (aux_sym_4839 (auxDef_97 c a) x x') → (t (aux_sym_4839 (c (aux_sym_9080 r)) x y) ↔ t (aux_sym_4839 (c (aux_sym_9080 r)) x' y))) h.1.2
    have h2 := aux_lem_17813 (A := fun y y' x => t (aux_sym_4839 (auxDef_97 c b) y y') → (t (aux_sym_4839 (c (aux_sym_9080 r)) x y) ↔ t (aux_sym_4839 (c (aux_sym_9080 r)) x y'))) h.2
    exact iff_of_eq ((aux_eq_lem_2183 (fun x => t (aux_sym_4839 (c (aux_sym_9080 r)) x (Quot.out (mk c t y b)))) (fun x x' k => propext (h1 x x' _ k)) x).trans
      (aux_eq_lem_2183 (fun y => t (aux_sym_4839 (c (aux_sym_9080 r)) x y)) (fun y y' k => propext (h2 y y' x k)) y))

theorem aux_iff_lem_188 (s : σ) : AuxNs149 (U := ∀ s, aux_sym_10005 s) (fun c t => ∀ x y, mk c t x s = mk c t y s ↔ t (aux_sym_4839 (auxDef_97 c s) x y))
    fun c D B => ∀ x y, aux_decl_513 D B (aux_sym_4839 (auxDef_97 c s) x y) ↔ val D B x s = val D B y s :=
  ((aux_iff_lem_73 fun x y : aux_sym_10005 s => x = y).aux_sym_3354 (fun c => aux_sym_8606.aux_sym_4839 (auxDef_97 c s) .id .id) fun _ _ _ h _ => (h _ _).2 rfl).mono
    (fun _ _ h x y => ⟨fun e => (h.1 x y).1 (by rw [e]; exact (h.1 y y).2 (h.2 y)), fun k => Quot.sound k⟩) fun _ _ _ h => h

theorem aux_eq_lem_2730 {s : σ} (a : aux_sym_10005 s) : AuxNs149 (U := ∀ s, aux_sym_10005 s) (fun _ _ => True) fun c D B => val D B (aux_decl_176 (c (aux_sym_5059 fun _ => a)) 0) s = a :=
  (AuxNs149.sym _).mono (fun _ _ h => h) fun _ _ B h => aux_eq_lem_10917 h B 0

theorem computable_eq_of_list_lem {Γ : List σ} {s : σ} {τ : ∀ M : AuxNs3011 aux_sym_10005, aux_sym_6649 M Γ → M.T s} (h : aux_sym_2464 Γ s τ) : ∃ f : (aux_sym_9860 (∀ s, aux_sym_10005 s) → ℕ) → ℕ → ℕ,
    (∀ c, Primrec (f c)) ∧ AuxNs149 (fun c t => ∀ e, τ (aux_sym_6412 c t) (aux_sym_10280 c t Γ e) = mk c t (f c e) s)
      fun c D B => ∀ e, τ (aux_sym_5737 aux_sym_10005) (aux_sym_5432 D B Γ e) = val D B (f c e) s := by
  induction h with
  | hd Γ s => exact ⟨fun _ e => aux_decl_87 e 0, fun _ => computable_lem_841 0, .triv (fun _ _ _ => rfl) fun _ _ _ _ => rfl⟩
  | aux_sym_4070 s' _ ih =>
    obtain ⟨f, a, b⟩ := ih
    exact ⟨fun c e => f c e.unpair.2, fun c => (a c).comp computable_lem_728,
      b.mono (fun _ _ h e => h e.unpair.2) fun _ _ _ h e => h e.unpair.2⟩
  | aux_sym_1771 Γ s a => exact ⟨fun c _ => aux_decl_176 (c (aux_sym_5059 fun _ => a)) 0, fun _ => .const _,
      (aux_eq_lem_2730 a).mono (fun _ _ _ _ => rfl) fun _ _ _ h _ => h.symm⟩
  | ap g _ _ ih ih' =>
    obtain ⟨f, a, b⟩ := ih
    obtain ⟨f', a', b'⟩ := ih'
    exact ⟨fun c e => aux_decl_651 (c (auxDef_409 g)) (f c e) (f' c e), fun c => computable_lem_729 _ (computable_lem_732 (a c) (a' c)),
      ((b.aux_decl_400 b').aux_decl_400 (aux_eq_lem_5514 g)).mono (fun c t h e => (congrArg₂ ((aux_sym_6412 c t).ap g) (h.1.1 e) (h.1.2 e)).trans (h.2 _ _))
        fun _ _ _ h e => (congrArg₂ g (h.1.1 e) (h.1.2 e)).trans (h.2 _ _).symm⟩

theorem iff_of_list_lem_3 {Γ : List σ} {φ : ∀ M : AuxNs3011 aux_sym_10005, aux_sym_6649 M Γ → Prop} (h : aux_sym_4950 Γ φ) : ∃ P : (aux_sym_9860 (∀ s, aux_sym_10005 s) → ℕ) → ℕ → (ℕ → Prop) → Prop,
    (∀ c, aux_sym_8606 (P c)) ∧ AuxNs149 (fun c t => ∀ e, φ (aux_sym_6412 c t) (aux_sym_10280 c t Γ e) ↔ P c e t)
      fun c D B => ∀ e, φ (aux_sym_5737 aux_sym_10005) (aux_sym_5432 D B Γ e) ↔ P c e (aux_decl_513 D B) := by
  induction h with
  | @eq Γ s _ _ h h' =>
    obtain ⟨f, a, b⟩ := computable_eq_of_list_lem h
    obtain ⟨f', a', b'⟩ := computable_eq_of_list_lem h'
    exact ⟨fun c e t => t (aux_sym_4839 (auxDef_97 c s) (f c e) (f' c e)), fun c => .aux_sym_4839 _ (a c) (a' c),
      ((b.aux_decl_400 b').aux_decl_400 (aux_iff_lem_188 s)).mono (fun c t h e => (iff_of_eq (congrArg₂ Eq (h.1.1 e) (h.1.2 e))).trans (h.2 _ _))
        fun _ _ _ h e => (iff_of_eq (congrArg₂ Eq (h.1.1 e) (h.1.2 e))).trans (h.2 _ _).symm⟩
  | aux_sym_1168 r h h' =>
    obtain ⟨f, a, b⟩ := computable_eq_of_list_lem h
    obtain ⟨f', a', b'⟩ := computable_eq_of_list_lem h'
    exact ⟨fun c e t => t (aux_sym_4839 (c (aux_sym_9080 r)) (f c e) (f' c e)), fun c => .aux_sym_4839 _ (a c) (a' c),
      ((b.aux_decl_400 b').aux_decl_400 (aux_iff_lem_73 r)).mono
        (fun c t h e => (iff_of_eq (congrArg₂ ((aux_sym_6412 c t).aux_sym_1168 r) (h.1.1 e) (h.1.2 e))).trans (h.2 _ _))
        fun _ _ _ h e => (iff_of_eq (congrArg₂ r (h.1.1 e) (h.1.2 e))).trans (h.2 _ _).symm⟩
  | not _ ih =>
    obtain ⟨P, a, b⟩ := ih
    exact ⟨fun c e t => ¬ P c e t, fun c => (a c).aux_decl_246, b.mono (fun _ _ h e => not_congr (h e)) fun _ _ _ h e => not_congr (h e)⟩
  | and _ _ ih ih' =>
    obtain ⟨P, a, b⟩ := ih
    obtain ⟨P', a', b'⟩ := ih'
    exact ⟨fun c e t => P c e t ∧ P' c e t, fun c => (a c).aux_decl_400 (a' c),
      (b.aux_decl_400 b').mono (fun _ _ h e => and_congr (h.1 e) (h.2 e)) fun _ _ _ h e => and_congr (h.1 e) (h.2 e)⟩
  | @all Γ s φ _ ih =>
    obtain ⟨P, a, b⟩ := ih
    obtain ⟨F, hF⟩ : ∃ F : (ℕ → ∀ s, aux_sym_10005 s) → aux_sym_10005 s, ∀ w, φ (aux_sym_5737 aux_sym_10005) (F w, aux_decl_410 (aux_sym_5737 aux_sym_10005) Γ w) → ∀ x : aux_sym_10005 s, φ (aux_sym_5737 aux_sym_10005) (x, aux_decl_410 (aux_sym_5737 aux_sym_10005) Γ w) :=
      ⟨fun w => epsilon fun x : aux_sym_10005 s => ¬ φ (aux_sym_5737 aux_sym_10005) (x, aux_decl_410 (aux_sym_5737 aux_sym_10005) Γ w), fun w h x => by_contra fun n =>
        epsilon_spec (p := fun x : aux_sym_10005 s => ¬ φ (aux_sym_5737 aux_sym_10005) (x, aux_decl_410 (aux_sym_5737 aux_sym_10005) Γ w)) ⟨x, n⟩ h⟩
    have g : ∀ c, aux_sym_8606 fun e t => P c (Nat.pair (aux_decl_176 (c (aux_sym_5059 F)) e) e) t := fun c =>
      (a c).comp (Primrec₂.natPair.comp (computable_lem_729 _ .id) .id)
    have k : ∀ c D B, ((∀ e, φ (aux_sym_5737 aux_sym_10005) (aux_sym_5432 D B (s :: Γ) e) ↔ P c e (aux_decl_513 D B)) ∧ D (c (aux_sym_5059 F)) = aux_sym_5059 F) →
        ∀ e, (∀ x : aux_sym_10005 s, φ (aux_sym_5737 aux_sym_10005) (x, aux_sym_5432 D B Γ e)) ↔ P c (Nat.pair (aux_decl_176 (c (aux_sym_5059 F)) e) e) (aux_decl_513 D B) := fun c D B h e => by
      rw [← h.1, aux_eq_lem_3203, aux_eq_lem_10917 h.2]
      exact ⟨fun h => h _, hF _⟩
    refine ⟨_, g, ((b.aux_decl_400 (AuxNs149.sym (aux_sym_5059 F))).aux_sym_3354 (fun c => ((g c).comp computable_lem_728).aux_lem_508 (a c))
      fun c D B h e m => (h.1 e).1 ((k c D B h _).2 m _)).mono (fun c t h e => ⟨fun m => (h.1.1 _).1 ?_, fun m x => ?_⟩) k⟩
    · rw [aux_eq_lem_13523]; exact m _
    · obtain ⟨x, rfl⟩ := Quot.exists_rep x
      have := (h.1.1 _).2 (h.2 (Nat.pair x e) (by rw [Nat.unpair_pair]; exact m))
      rw [aux_eq_lem_13523] at this
      exact this
end
end AuxNs1903.AuxNs988

namespace AuxNs1903
open AuxNs988
theorem aux_sym_9763 : computableDef_191 := by
  rintro σ aux_sym_10005 _ n z sc lt aux_sym_8494 ⟨φ, hφ, h0, H⟩
  obtain ⟨P, a, b⟩ := iff_of_list_lem_3 hφ
  obtain ⟨c, D, A, g, h1, h2⟩ := ((b.aux_decl_400 ((aux_eq_lem_5514 sc).aux_decl_400 (aux_eq_lem_2730 z))).aux_decl_400 ((aux_iff_lem_73 lt).aux_decl_400 (aux_iff_lem_73 aux_sym_8494))).aux_sym_249
  let nm : ℕ → ℕ := fun k => (fun x => aux_decl_651 (c (auxDef_409 sc)) x x)^[k] (aux_decl_176 (c (aux_sym_5059 fun _ => z)) 0)
  have aux_sym_2030 : Primrec nm := Primrec.nat_iterate (h := fun (_ : ℕ) x => aux_decl_651 (c (auxDef_409 sc)) x x) .id (.const _)
    ((computable_lem_729 _ (computable_lem_732 .id .id)).comp .snd)
  obtain ⟨G, hG, h⟩ := (((g.comp computable_lem_728).aux_decl_400 ((a c).comp (.const 0))).aux_decl_400 ((aux_sym_8606.aux_sym_4839 (c (aux_sym_9080 lt)) (aux_sym_2030.comp computable_lem_728) (.const 0)).aux_decl_400
    (aux_sym_8606.aux_sym_4839 (c (aux_sym_9080 aux_sym_8494)) (aux_sym_2030.comp (computable_lem_841 0)) (.const 0)))).aux_decl_239 fun k t => by
      by_contra aux_sym_8036
      simp only [not_exists, not_not, Nat.unpair_pair, aux_eq_lem_659] at aux_sym_8036
      obtain ⟨⟨r1, r2, -⟩, aux_sym_1252, aux_sym_8663⟩ := h1 t fun e => (aux_sym_8036 e).1.1
      have e : ∀ j, (aux_sym_6412 c t).aux_sym_373 z sc j = mk c t (nm j) n := fun j =>
        ((show Function.Semiconj (fun x => mk c t x n) (fun x => aux_decl_651 (c (auxDef_409 sc)) x x) fun x => (aux_sym_6412 c t).ap sc x x from
          fun x => (r2 x x).symm).iterate_right j _).symm
      refine H (aux_sym_6412 c t) ((r1 0).2 (aux_sym_8036 0).1.2) k (mk c t 0 n) (fun j => ?_) ?_
      · rw [e]; exact (aux_sym_1252 _ _).2 (aux_sym_8036 j).2.1
      · rw [e]; exact (aux_sym_8663 _ _).2 (aux_sym_8036 0).2.2
  refine ⟨G, hG, fun k B hB hb => ?_⟩
  obtain ⟨j, hj, hn⟩ := h k (aux_decl_513 D (aux_sym_238 B))
  obtain ⟨aux_sym_6612, ⟨r1, r2, aux_sym_1726⟩, aux_sym_1252, aux_sym_8663⟩ := h2 (aux_sym_238 B)
  have e : ∀ j, val D (aux_sym_238 B) (nm j) n = (aux_sym_5737 aux_sym_10005).aux_sym_373 z sc j := fun j =>
    ((show Function.Semiconj (fun x => val D (aux_sym_238 B) x n) (fun x => aux_decl_651 (c (auxDef_409 sc)) x x) fun x => sc x x from
      fun x => r2 x x).iterate_right j _).trans (congrArg (fun x => sc x x)^[j] aux_sym_1726)
  simp only [Nat.unpair_pair, aux_eq_lem_659] at hn
  refine hn ⟨⟨aux_sym_6612 j, (r1 0).1 h0⟩, (aux_sym_1252 _ _).2 ?_, (aux_sym_8663 _ _).2 ?_⟩
  · rw [e, aux_sym_290, aux_eq_lem_5809]; exact hB j hj
  · rw [e, aux_sym_290, aux_eq_lem_5809]; exact hb
end AuxNs1903
