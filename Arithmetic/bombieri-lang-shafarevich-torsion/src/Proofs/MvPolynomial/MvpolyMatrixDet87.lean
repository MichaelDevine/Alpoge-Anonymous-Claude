import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.MvPolynomial.MvpolyComplexOption2

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.E
open MvPolynomial aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 aux_sym_4033.aux_sym_7037 aux_sym_4033.aux_sym_7037.aux_sym_10384
namespace aux_sym_4995
abbrev AuxNs292 (N p a : ℕ) : Type := Fin N × (Fin a → Fin p → Fin N)
section
variable {N p a : ℕ} {J : Type} (e : ℕ) (G : J → aux_sym_123 N ℂ) (q : AuxNs292 N p a → aux_sym_123 N ℂ) (x : Fin N → ℂ) (w : Fin p × Fin N → ℂ)
def aux_sym_389 (u u' : AuxNs292 N p a) : ℂ := x u'.1 ^ e * (∏ t, (Matrix.of fun i j => w (i, u'.2 t j)).det) * eval x (q u)
def aux_sym_10729 : Prop := (∀ v : Fin p × J, ∑ m, eval x (pderiv m (G v.2)) * w (v.1, m) = 0) → ∀ v : AuxNs292 N p a × AuxNs292 N p a, aux_sym_389 e q x w v.1 v.2 = aux_sym_389 e q x w v.2 v.1
def aux_sym_7296 : Prop := aux_sym_3628 G x → (¬ ∀ u, eval x (q u) = 0) ∧ ∀ w, aux_sym_10729 e G q x w
def aux_sym_1455 (D : ℕ) : Prop := (∀ u, (q u).IsHomogeneous D) ∧ ∀ x, aux_sym_7296 e G q x
end
theorem aux_decl_273 {N : ℕ} {J : Type} (n a b e : ℕ) (G : J → aux_sym_123 N ℂ) : mvpolyMatrixDetDef_33 n a b e G ↔
    ∃ q : AuxNs292 N (n + 1) a → aux_sym_123 N ℂ, (∀ u, (q u).totalDegree ≤ e + a * (n + 1) + b) ∧ aux_sym_1455 e G q (e + a * (n + 1) + b) :=
  ⟨fun ⟨γ, h1, h2⟩ => ⟨fun u => γ u.1 u.2, fun _ => (h1 _ _).totalDegree_le, fun _ => h1 _ _, fun x p => ⟨fun z => (h2 x p).1.elim fun l ⟨S, s⟩ => s (z (l, S)),
    fun w t v => (h2 x p).2 (fun i m => w (i, m)) (fun i j => t (i, j)) v.1.1 v.2.1 v.1.2 v.2.2⟩⟩,
  fun ⟨q, _, h1, h2⟩ => ⟨fun l S => q (l, S), fun _ _ => h1 _, fun x p => ⟨(not_forall.1 (h2 x p).1).elim fun u s => ⟨u.1, u.2, s⟩,
    fun w t l l' S S' => (h2 x p).2 (fun u => w u.1 u.2) (fun u => t u.1 u.2) ((l, S), (l', S'))⟩⟩⟩
structure aux_sym_10496 (Γ : AuxStruct232) {J : Γ.α → Type} [∀ z, aux_decl_845 (J z)] {N p a : Γ.α → ℕ} (e : Γ.α → ℕ) (G : ∀ z, J z → aux_sym_123 (N z) ℂ) (q : ∀ z, AuxNs292 (N z) (p z) (a z) → aux_sym_123 (N z) ℂ) : Prop where
  t : aux_sym_6522 Γ J
  N : aux_sym_4937 Γ N
  p : aux_sym_4937 Γ p
  a : aux_sym_4937 Γ a
  e : aux_sym_4937 Γ e
  G : aux_sym_8188 Γ G
  q : aux_sym_8188 Γ q
variable (K : AuxStruct41) (M : auxDef_11555) {Γ Δ : AuxStruct232} {σ : Δ.α → Γ.α} {J : Γ.α → Type} [∀ z, aux_decl_845 (J z)] {N p a e : Γ.α → ℕ} {G : ∀ z, J z → aux_sym_123 (N z) ℂ}
  {q : ∀ z, AuxNs292 (N z) (p z) (a z) → aux_sym_123 (N z) ℂ} {x : ∀ z, Fin (N z) → ℂ} {w : ∀ z, Fin (p z) × Fin (N z) → ℂ}
include K
theorem aux_lem_23339 (m : aux_sym_328 Γ Δ σ) (h : aux_sym_8188 Γ G) {j : ∀ b, J (σ b)} (hj : AuxStruct54 Δ j) : aux_sym_3715 Δ fun b => G (σ b) (j b) := (aux_sym_5409 K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
theorem aux_lem_23430 (m : aux_sym_328 Γ Δ σ) (h : aux_sym_8188 Γ G) : aux_sym_8188 Δ fun b => G (σ b) := (aux_lem_23339 K (aux_sym_9701 K m (aux_lem_409 K Δ fun b => J (σ b))) h (aux_decl_434 K Δ fun b => J (σ b)) :)
theorem aux_sym_3516 (h : aux_sym_8188 Γ G) {j : ∀ b, J b} (hj : AuxStruct54 Γ j) : aux_sym_3715 Γ fun b => G b (j b) := (aux_lem_23339 K (K.mor Γ J).1 h hj :)
theorem aux_sym_2681 (hN : aux_sym_4937 Γ N) (hp : aux_sym_4937 Γ p) (ha : aux_sym_4937 Γ a) : aux_sym_6522 Γ fun z => AuxNs292 (N z) (p z) (a z) := aux_sym_10172 K (aux_sym_7006 K hN) (aux_sym_4196 K (aux_sym_4196 K (aux_sym_7006 K hN) hp) ha)
theorem aux_sym_10496.aux_decl_11 (h : aux_sym_10496 Γ e G q) (m : aux_sym_328 Γ Δ σ) : aux_sym_10496 Δ (fun b => e (σ b)) (fun b => G (σ b)) fun b => q (σ b) :=
  ⟨aux_sym_9633 K m h.t, aux_sym_4826 K m h.N, aux_sym_4826 K m h.p, aux_sym_4826 K m h.a, aux_sym_4826 K m h.e, (aux_lem_23430 K m h.G :), (aux_lem_23430 K m h.q :)⟩
theorem aux_decl_35 (h : aux_sym_10496 Γ e G q) (hx : aux_sym_3583 Γ x) (hw : aux_sym_3583 Γ w) {v : ∀ z, Fin (p z) × J z} (aux_sym_6589 : AuxStruct54 Γ v) : aux_sym_4950 Γ fun z => ∑ m, eval (x z) (pderiv m (G z (v z).2)) * w z ((v z).1, m) = 0 := by
  have g : aux_sym_3715 Γ fun z => G z (v z).2 := aux_sym_3516 K h.G (aux_sym_8050 K aux_sym_6589).2
  have r : aux_sym_3583 Γ fun z m => w z ((v z).1, m) := aux_lem_28074 K hw (aux_sym_8050 K aux_sym_6589).1
  have s : aux_sym_3583 Γ fun z m => eval (x z) (pderiv m (G z (v z).2)) := aux_sym_10083 K fun _ _ m _ hi => by
    have y := aux_sym_7006 K (aux_sym_4826 K m h.N)
    have g' := aux_sym_5409 K m g
    have x' := aux_sym_1632 K m hx
    have d := mvpoly_lem_192 K y g' hi
    exact (aux_sym_1783 K y d x' :)
  exact eq K (K.aux_sym_8752.2.2.2 Γ _ (aux_sym_7006 K h.N) (fun z m => eval (x z) (pderiv m (G z (v z).2)) * w z ((v z).1, m)) (aux_sym_255 K s r)).1 (aux_decl_148 K Γ)
include M
theorem det_lem_60 (hp : aux_sym_4937 Γ p) (hw : aux_sym_3583 Γ w) {S : ∀ z, Fin (p z) → Fin (N z)} (hS : AuxStruct54 Γ S) : aux_sym_2464 Γ fun z => (Matrix.of fun i j => w z (i, S z j)).det :=
  M.2.2.2 Γ p (fun z u => w z (u.1, S z u.2)) hp (aux_sym_10083 K fun _ _ m _ hu => (aux_sym_2443 K m hw (aux_sym_2935 K (aux_sym_8050 K hu).1 (aux_decl_316 K (aux_sym_2382 K m hS) (aux_sym_8050 K hu).2)) :))
theorem sd (h : aux_sym_10496 Γ e G q) (hx : aux_sym_3583 Γ x) (hw : aux_sym_3583 Γ w) {u u' : ∀ z, AuxNs292 (N z) (p z) (a z)} (hu : AuxStruct54 Γ u) (hu' : AuxStruct54 Γ u') : aux_sym_2464 Γ fun z => aux_sym_389 (e z) (q z) (x z) (w z) (u z) (u' z) := by
  have r : AuxStruct54 Γ fun z => (u' z).2 := (aux_sym_8050 K hu').2
  have s : aux_sym_3583 Γ fun z t => (Matrix.of fun i j => w z (i, (u' z).2 t j)).det := aux_sym_10083 K fun _ _ m _ ht => (det_lem_60 K M (aux_sym_4826 K m h.p) (aux_sym_1632 K m hw) (aux_decl_316 K (aux_sym_2382 K m r) ht) :)
  exact aux_sym_255 K (aux_sym_255 K (aux_sym_9569 K (aux_sym_2072 K hx (aux_sym_8050 K hu').1) h.e) (K.aux_sym_8752.2.2.2 Γ _ (aux_sym_7006 K h.a) _ s).2.1) (aux_sym_1783 K (aux_sym_7006 K h.N) (aux_sym_3516 K h.q hu) hx)
variable [∀ z, Fintype (J z)]
theorem aux_sym_8407 (h : aux_sym_10496 Γ e G q) (hx : aux_sym_3583 Γ x) (hw : aux_sym_3583 Γ w) : aux_sym_4950 Γ fun z => aux_sym_10729 (e z) (G z) (q z) (x z) (w z) := by
  have y := aux_sym_2681 K h.N h.p h.a
  have s : aux_sym_4950 Γ fun z => ∀ v : Fin (p z) × J z, ∑ m, eval (x z) (pderiv m (G z v.2)) * w z (v.1, m) = 0 :=
    aux_sym_5436 K (aux_sym_10172 K (aux_sym_7006 K h.p) h.t) fun _ _ m _ aux_sym_6589 => (aux_decl_35 K (h.aux_decl_11 K m) (aux_sym_1632 K m hx) (aux_sym_1632 K m hw) aux_sym_6589 :)
  have r : aux_sym_4950 Γ fun z => ∀ v : AuxNs292 (N z) (p z) (a z) × AuxNs292 (N z) (p z) (a z), aux_sym_389 (e z) (q z) (x z) (w z) v.1 v.2 = aux_sym_389 (e z) (q z) (x z) (w z) v.2 v.1 :=
    aux_sym_5436 K (aux_sym_10172 K y y) fun _ _ m _ aux_sym_6589 => (eq K (sd K M (h.aux_decl_11 K m) (aux_sym_1632 K m hx) (aux_sym_1632 K m hw) (aux_sym_8050 K aux_sym_6589).1 (aux_sym_8050 K aux_sym_6589).2)
      (sd K M (h.aux_decl_11 K m) (aux_sym_1632 K m hx) (aux_sym_1632 K m hw) (aux_sym_8050 K aux_sym_6589).2 (aux_sym_8050 K aux_sym_6589).1) :)
  exact aux_decl_375 K s r
theorem aux_sym_6691 (pf : mvpolyMatrixDetDef_26) (h : aux_sym_10496 Γ e G q) (hx : aux_sym_3583 Γ x) : aux_sym_4950 Γ fun z => aux_sym_7296 (e z) (G z) (q z) (x z) := by
  have s : aux_sym_4950 Γ fun z => ∀ u, eval (x z) (q z u) = 0 :=
    aux_sym_5436 K (aux_sym_2681 K h.N h.p h.a) fun Δ _ m _ hu => (eq K (aux_sym_1783 K (aux_sym_7006 K (aux_sym_4826 K m h.N)) (aux_lem_23339 K m h.q hu) (aux_sym_1632 K m hx)) (aux_decl_148 K Δ) :)
  have r : aux_sym_4950 Γ fun z => ∀ w, aux_sym_10729 (e z) (G z) (q z) (x z) w := aux_sym_7835 K (aux_sym_10172 K (aux_sym_7006 K h.p) (aux_sym_7006 K h.N)) fun _ _ m _ hw => (aux_sym_8407 K M (h.aux_decl_11 K m) (aux_sym_1632 K m hx) hw :)
  have c : aux_sym_4950 Γ fun z => aux_sym_3628 (G z) (x z) := aux_sym_208 K (aux_sym_7006 K h.N) (S := fun z => {x | aux_sym_3628 (G z) x}) (pf.2 Γ J h.t N G h.N h.G).1 hx
  exact aux_decl_375 K c (aux_sym_5420 K (aux_lem_440 K s) r)
theorem aux_sym_5404 (aux_sym_2417 : mvpolyComplexCoeffDef_10) (pf : mvpolyMatrixDetDef_26) (h : aux_sym_10496 Γ e G q) {D : Γ.α → ℕ} (hD : aux_sym_4937 Γ D) : aux_sym_4950 Γ fun z => aux_sym_1455 (e z) (G z) (q z) (D z) := by
  have s : aux_sym_4950 Γ fun z => ∀ u, (q z u).IsHomogeneous (D z) := aux_sym_5436 K (aux_sym_2681 K h.N h.p h.a) fun Δ _ m _ hu =>
    have k := aux_sym_2417.1 Δ _ (aux_sym_7006 K (aux_sym_4826 K m h.N))
    ((k.2 _ _ _ (k.1 (fun _ _ => 0) (aux_decl_148 K _)) (aux_lem_23339 K m h.q hu) (aux_sym_4826 K m hD)).2.2.1 :)
  have r : aux_sym_4950 Γ fun z => ∀ x, aux_sym_7296 (e z) (G z) (q z) x := aux_sym_7835 K (aux_sym_7006 K h.N) fun _ _ m _ hx => (aux_sym_6691 K M pf (h.aux_decl_11 K m) hx :)
  exact aux_sym_5420 K s r
end aux_sym_4995
open aux_sym_4995 in
theorem aux_lem_1204 : LogStruct8 → mvpolyComplexCoeffDef_10 → mvpolyMatrixDetDef_26 → auxDef_4234 := fun f aux_sym_2417 pf Γ J _ _ t N G hN hG n a b e hn ha hb he => by
  have K := f.toAuxStruct41
  have hp : aux_sym_4937 Γ fun z => n z + 1 := aux_lem_11114 K hn (aux_sym_2745 1)
  have hD : aux_sym_4937 Γ fun z => e z + a z * (n z + 1) + b z := aux_lem_11114 K (aux_lem_11114 K he (aux_lem_30096 K ha hp)) hb
  exact aux_decl_314 (aux_sym_2417.2.2 Γ _ (aux_sym_2681 K hN hp ha) N _ (fun z q => aux_sym_1455 (e z) (G z) q (e z + a z * (n z + 1) + b z)) hN hD fun _ _ q m hq =>
    (aux_sym_5404 K f.more aux_sym_2417 pf ⟨aux_sym_9633 K m t, aux_sym_4826 K m hN, aux_sym_4826 K m hp, aux_sym_4826 K m ha, aux_sym_4826 K m he, (aux_lem_23430 K m hG :), hq⟩ (aux_sym_4826 K m hD) :)) fun z => aux_decl_273 _ _ _ _ _
end aux_sym_7646.E
