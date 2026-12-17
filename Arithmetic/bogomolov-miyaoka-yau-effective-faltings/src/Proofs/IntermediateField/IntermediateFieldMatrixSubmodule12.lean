import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixInjective
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq27

noncomputable section

namespace aux_sym_5167.aux_sym_7037.AuxNs1238

open Module AuxNs6291 IntermediateField AuxNs5946 AuxNs6225 AuxNs6225.AuxStruct29 AuxNs6225.AuxNs96 IntermediateFieldMvpolyNs38 AuxNs6225.AuxNs1402.AuxNs77
open scoped Classical

abbrev aux_sym_788 (r M : ℕ) : Type := Fin r × Fin M ⊕ Fin r × Fin M

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {r M : ℕ}

def Dual (X : Frame k K) (Q : Fin M → aux_sym_9762 k K) (w : ℕ) (σ : Fin r → Fin M) (A : aux_sym_788 r M → k) (f : Fin r → K) :
    Prop := AuxNs146 X w f ∧ (∀ t : Fin r × Fin r, A (.inl (t.1, σ t.2)) = (if t.1 = t.2 then 1 else 0 : ℕ)) ∧
  (∀ t, A (.inl t) = (Q t.2).val (f t.1)) ∧ ∀ t, A (.inr t) = (Q t.2).val (X.D (f t.1))

variable {X : Frame k K} {Q : Fin M → aux_sym_9762 k K} {w : ℕ} {σ : Fin r → Fin M} {A A' : aux_sym_788 r M → k} {f f' : Fin r → K}

theorem Dual.aux_sym_303 (h : Dual X Q w σ A f) : (aux_sym_5600 Q f).submatrix id σ = 1 := by
  ext i j
  refine (h.2.2.1 (i, σ j)).symm.trans ((h.2.1 (i, j)).trans ?_)
  simp [Matrix.one_apply]

variable [AuxNs699 k K] {s L : ℕ} {b : Fin s → k} (hb : AuxNs364 X b) (hw : 0 < w) (hL : AuxNs3805 X s w L)
  (hQ : Set.range Q = aux_sym_7090 X b L)
include hb hw hL hQ

theorem Dual.aux_lem_392 (aux_sym_6979 : AuxNs395) (h : Dual X Q w σ A f) (h' : Dual X Q w σ A' f') : A = A' := by
  choose g hg using fun i => (Submodule.mem_span_range_iff_exists_fun k).1 (h.1.2 ▸ AuxNs146.aux_sym_208 h'.1 i)
  have e := ((aux_sym_6979 k K X s b hb L w M Q r f hw hL hQ (AuxNs146.aux_sym_208 h.1)).2.1 r (.of g)).1
  simp only [Matrix.of_apply, hg] at e
  have e1 : Matrix.of g = 1 := by
    rw [← h'.aux_sym_303, e, Matrix.submatrix_mul _ _ id id σ Function.bijective_id, h.aux_sym_303]
    simp
  obtain rfl : f = f' := funext fun i => by
    have this (j : Fin r) : g i j = if i = j then 1 else 0 := (congrFun (congrFun e1 i) j).trans Matrix.one_apply
    simp [← hg i, this]
  funext t
  rcases t with t | t
  exacts [(h.2.2.1 t).trans (h'.2.2.1 t).symm, (h.2.2.2 t).trans (h'.2.2.2 t).symm]

theorem aux_lem_11435 (no : AuxStruct29.AuxNs285) (h : AuxNs146 X w f) : ∃ (σ : Fin r → Fin M) (A : aux_sym_788 r M → k) (f : Fin r → K),
    Dual X Q w σ A f := by
  obtain ⟨σ, f, h1, h2⟩ := (no k K X s b hb L w M Q r f hw hL hQ (AuxNs146.aux_sym_208 h) h).1
  refine ⟨σ, Sum.elim (fun t => (Q t.2).val (f t.1)) fun t => (Q t.2).val (X.D (f t.1)), f, h1, fun t => ?_,
    fun _ => rfl, fun _ => rfl⟩
  refine (congrFun (congrFun h2 t.1) t.2).trans ?_
  simp [Matrix.one_apply]

omit hb hL hQ in
theorem Dual.lift (sp : AuxNs96.AuxNs263) {k' K' : Type} [Field k'] [Field K'] [Algebra k' K'] [AuxNs699 k' K']
    {φ : k →+* k'} {j : K →+* K'} {X' : Frame k' K'} {pl : aux_sym_9762 k K → aux_sym_9762 k' K'} (hx : X'.x = j X.x)
    (hl : AuxNs6770 (pure () : Ultrafilter Unit) (F := fun _ => K') (fun _ => φ) fun _ => j)
    (hσ : aux_sym_2941 (pure () : Ultrafilter Unit) (F := fun _ => K') (fun _ => φ) (fun _ => j) fun _ => pl)
    (hg : 2 ≤ aux_sym_2928 k K) (h : Dual X Q w σ A f) :
    Dual X' (fun i => pl (Q i)) w σ (fun t => φ (A t)) fun i => j (f i) := by
  have val (P) (u : K) : (pl P).val (j u) = φ (P.val u) := (hσ.val P u).exists.choose_spec
  have aux_sym_1508 (u : K) : X'.D (j u) = j (X.D u) := by
    have : X'.D (j u) = j (X.D u) * X'.D (j X.x) :=
      (sp.deriv _ _ _ _ _ _ _ _ hl X (fun _ => X'.D) u).exists.choose_spec
    rwa [← hx, X'.hD, mul_one] at this
  exact ⟨((sp.aux_sym_4531 _ _ _ _ _ _ _ _ hl X (fun _ => X') _ (.of_forall fun _ => hx) hσ w).2 hg hw r f
    h.1).exists.choose_spec,
      fun t => by simp only [h.2.1 t, map_natCast], fun t => by simp only [h.2.2.1 t, val],
      fun t => by simp only [h.2.2.2 t, aux_sym_1508, val]⟩

end

theorem aux_exists_lem_16 (aux_sym_9502 : aux_decl_471) (wl : aux_decl_592) {Γ : AuxStruct121} {C X s b} {r M : Γ.P → ℕ} (w : ℕ) {A Q}
    (σ : ∀ π, Fin (r π) → Fin (M π)) (h : aux_decl_755 Γ C X s b) (hr : AuxNs5212 r) (hM : AuxNs5212 M)
    (hA : AuxNs3301 Γ (fun π => aux_sym_788 (r π) (M π)) A) (hQ : AuxNs6653 Γ C (fun π => Fin (M π)) Q) :
    AuxNs111 Γ fun π x => ∃ f, Dual (X π x) (Q π x) w (σ π) (A π x) f := by
  obtain ⟨g, tg, hg⟩ := aux_sym_9502.fn.fld_779 h.cur
  obtain ⟨e, aux_sym_7413, he⟩ := h.x.1
  refine aux_sym_9502.fn.ex (W := fun π => Fin (r π)) (R := fun π x f => Dual (X π x) (Q π x) w (σ π) (A π x) f)
    (fun π => w * (2 * g π + 2 * e π)) h.cur (by fun_prop) (fun π x f hf => ⟨f, fun i => ?_, hf⟩) fun Γ' ρ f hf => ?_
  · refine ((aux_sym_9502.form ℂ _).form _ w _ (AuxNs146.aux_sym_208 hf.1 i)).trans ?_
    have := hg π x
    have := he π x
    gcongr
  have p := pull h ρ
  have fr := AuxNs1384.fin (hr.comp ρ.aux_sym_939)
  have aux_sym_6060 := AuxNs1384.fin (hM.comp ρ.aux_sym_939)
  refine aux_sym_9502.defs.and (wl.basis p (.const w) (hr.comp ρ.aux_sym_939) hf) (aux_sym_9502.defs.and
    (aux_sym_9502.defs.fld_1068 (fr.aux_decl_100 fr) fun Γ'' υ t => aux_sym_9502.aux_sym_8752.eq ((hA.pull ρ).aux_lem_373 υ fun π => .inl ((t π).1, σ _ (t π).2))
      (aux_sym_9502.aux_sym_8752.nat ((AuxNs5212.const 1).aux_sym_224 fun π => by split_ifs <;> simp)))
    (aux_sym_9502.defs.and (aux_eq_lem_11022 aux_sym_9502 p.cur fr aux_sym_6060 (aux_sym_60 (hA.pull ρ) fun _ t => .inl t) (hQ.pull ρ) hf)
      (aux_eq_lem_11022 aux_sym_9502 (f := fun π x i => (X _ (ρ.pt x)).D (f π x i)) p.cur fr aux_sym_6060 (aux_sym_60 (hA.pull ρ) fun _ t => .inr t)
        (hQ.pull ρ) (AuxNs5427.intro fun Γ'' υ i => aux_sym_9502.fn.aux_sym_1508 (p.cur.pull υ) (p.x.pull υ) (hf.aux_lem_373 υ i)))))

structure aux_sym_5591 where
  (g n N s M : ℕ)
  ε : ℝ
  σ₁ : Fin g → Fin M
  σ₂ : Fin (dim g 2) → Fin M
  σ₃ : Fin (dim g 7) → Fin M
  σ₄ : Fin (dim g 17) → Fin M

instance : AuxNs32 aux_sym_5591 := ⟨fun π => π.g + π.n + π.N + π.s + π.M + sz π.ε⁻¹⟩

theorem aux_lem_18102 (π : aux_sym_5591) : sz π = π.g + π.n + π.N + π.s + π.M + sz π.ε⁻¹ := rfl

theorem aux_sym_939 {P : Type} [AuxNs32 P] {ρ : P → aux_sym_5591} (h : AuxNs5212 ρ) : (AuxNs5212 fun π => (ρ π).g) ∧ (AuxNs5212 fun π => (ρ π).n) ∧
    (AuxNs5212 fun π => (ρ π).N) ∧ (AuxNs5212 fun π => (ρ π).s) ∧ (AuxNs5212 fun π => (ρ π).M) ∧ AuxNs5212 fun π => (ρ π).ε⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h.aux_lem_20965 fun π => by simp only [aux_lem_18102, aux_lem_7592]; omega

abbrev aux_sym_384 (π : aux_sym_5591) : Type := (Box π.n ⊕ Fin π.s) ⊕ Fin π.M ⊕ (aux_sym_788 π.g π.M ⊕ aux_sym_788 (dim π.g 2) π.M) ⊕
  aux_sym_788 (dim π.g 7) π.M ⊕ aux_sym_788 (dim π.g 17) π.M

def aux_decl_51 (π : aux_sym_5591) : aux_sym_2427 (aux_sym_384 π) π.g π.s π.M := ⟨fun i => .inl (.inr i), fun j => .inr (.inl j),
  .of fun i j => .inr (.inr (.inl (.inl (.inl (i, j))))), .of fun i j => .inr (.inr (.inl (.inr (.inl (i, j))))),
  .of fun i j => .inr (.inr (.inr (.inl (.inl (i, j))))), .of fun i j => .inr (.inr (.inr (.inl (.inr (i, j))))),
  .of fun i j => .inr (.inr (.inr (.inr (.inl (i, j)))))⟩

section
variable (π : aux_sym_5591) {k K : Type} [Field k] [Field K] [Algebra k K] (y : aux_sym_384 π → k) (X : Frame k K)

def AuxNs17 (Q : Fin π.M → aux_sym_9762 k K) : Prop :=
  auxDef_6023 X (fun i => y (.inl (.inr i))) (33 * π.N ^ 2) (fun j => y (.inr (.inl j))) Q ∧
    (∃ f, Dual X Q 1 π.σ₁ (fun t => y (.inr (.inr (.inl (.inl t))))) f) ∧
    (∃ f, Dual X Q 2 π.σ₂ (fun t => y (.inr (.inr (.inl (.inr t))))) f) ∧
    (∃ f, Dual X Q 7 π.σ₃ (fun t => y (.inr (.inr (.inr (.inl t))))) f) ∧
    ∃ f, Dual X Q 17 π.σ₄ (fun t => y (.inr (.inr (.inr (.inr t))))) f

variable {π y X}

theorem aux_sym_3124 {s N : ℕ} (h : aux_sym_377 X + s ≤ N) : AuxNs3805 X s 32 (33 * N ^ 2) :=
  le_trans (aux_lem_19692 h 32).1 (by nlinarith [Nat.le_mul_self N])

theorem AuxNs17.aux_sym_6944 {z e Q} (hf : AuxNs177 π.g 2 2 π.N π.N z X (fun i => y (.inl (.inr i))) e) (h : AuxNs17 π y X Q) :
    ∃ D : AuxNs6173 k K π.g π.s π.M, D.aux_sym_7050 (33 * π.N ^ 2) ∧ (aux_decl_51 π).map y = D.aux_sym_10417 ∧ D.X = X := by
  obtain ⟨h0, ⟨f₁, h₁⟩, ⟨f₂, h₂⟩, ⟨f₃, h₃⟩, f₄, h₄⟩ := h
  refine ⟨⟨X, _, Q, f₁, f₂, f₃, f₄⟩, ⟨hf.low.1, hf.aux_sym_2928, hf.branch, h0.1, aux_sym_3124 hf.card, h₁.1, h₂.1, h₃.1, h₄.1⟩, ?_, rfl⟩
  simp only [aux_decl_51, aux_sym_2427.map, AuxNs6173.aux_sym_10417, aux_sym_2427.mk.injEq, true_and]
  exact ⟨funext h0.2, Matrix.ext fun i j => h₁.2.2.1 (i, j), Matrix.ext fun i j => h₂.2.2.1 (i, j),
    Matrix.ext fun i j => h₃.2.2.1 (i, j), Matrix.ext fun i j => h₃.2.2.2 (i, j), Matrix.ext fun i j => h₄.2.2.1 (i, j)⟩

end

def AuxNs5983 (π : aux_sym_5591) (y : aux_sym_384 π → ℂ) (C : AuxNs3853) : Prop := ∃ X e,
  AuxNs177 π.g 2 2 π.N π.N C.z X (fun i => y (.inl (.inr i))) e ∧ ∃ Q, AuxNs17 π y X Q

theorem of_complex_lem_224 (aux_sym_9502 : aux_decl_471) (wl : aux_decl_592) (Γ : AuxStruct121) (ρ : Γ.P → aux_sym_5591) (y : ∀ π, Γ.X π → aux_sym_384 (ρ π) → ℂ) (C)
    (h : AuxNs5212 ρ) (hy : AuxNs3301 Γ (fun π => aux_sym_384 (ρ π)) y) (hC : AuxNs4528 Γ C) :
    AuxNs111 Γ fun π x => AuxNs5983 (ρ π) (y π x) (C π x) := by
  obtain ⟨hg, -, hN, hs, hM, -⟩ := aux_sym_939 h
  refine wl.aux_sym_9617 (n₀ := fun _ => 2) (n₁ := fun _ => 2) (R := fun π x X _ => ∃ Q, AuxNs17 (ρ π) (y π x) X Q) hC hs
    (aux_sym_60 hy fun _ i => .inl (.inr i)) hg (.const 2) (.const 2) hN fun Γ' τ X e hX he _ => ?_
  have p : aux_decl_755 Γ' (τ.aux_decl_235 C) X _ _ := ⟨hC.pull τ, hX, hs.comp τ.aux_sym_939, aux_sym_60 (hy.pull τ) fun _ i => .inl (.inr i)⟩
  refine aux_sym_9502.pl.ex p.cur (.fin (hM.comp τ.aux_sym_939)) fun Γ'' υ Q hQ => ?_
  have t := τ.aux_sym_939.comp υ.aux_sym_939
  have hy' := (hy.pull τ).pull υ
  have p' := pull p υ
  have d (w : ℕ) := (AuxNs5212.const (2 * w - 1)).mul (AuxNs5212.aux_sym_60 (g := fun _ => 1) (hg.comp t))
  exact aux_sym_9502.defs.and (aux_lem_21150 aux_sym_9502 wl p' ((AuxNs5212.const 33).mul ((hN.comp t).pow (.const 2))) (hM.comp t)
    (aux_sym_60 hy' fun _ j => .inr (.inl j)) hQ) <| aux_sym_9502.defs.and
    (aux_exists_lem_16 aux_sym_9502 wl 1 _ p' (hg.comp t) (hM.comp t) (aux_sym_60 hy' fun _ t => .inr (.inr (.inl (.inl t)))) hQ) <| aux_sym_9502.defs.and
    (aux_exists_lem_16 aux_sym_9502 wl 2 _ p' (d 2) (hM.comp t) (aux_sym_60 hy' fun _ t => .inr (.inr (.inl (.inr t)))) hQ) <| aux_sym_9502.defs.and
    (aux_exists_lem_16 aux_sym_9502 wl 7 _ p' (d 7) (hM.comp t) (aux_sym_60 hy' fun _ t => .inr (.inr (.inr (.inl t)))) hQ)
    (aux_exists_lem_16 aux_sym_9502 wl 17 _ p' (d 17) (hM.comp t) (aux_sym_60 hy' fun _ t => .inr (.inr (.inr (.inr t)))) hQ)

theorem aux_lem_21901 (aux_sym_6979 : AuxNs395) (aux_sym_4077 : AuxNs324) (π : aux_sym_5591) (C : AuxNs3853) : AuxNs397 .inl fun y => AuxNs5983 π y C := fun c => by
  have one (X : Frame ℂ C.K) (Q) : {y | (∃ e, AuxNs177 π.g 2 2 π.N π.N C.z X (fun i => c (.inr i)) e) ∧ AuxNs17 π y X Q ∧
      y ∘ .inl = c}.Subsingleton := by
    rintro y ⟨⟨e, hf⟩, ⟨h0, ⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, _, h₄⟩, rfl⟩ y' ⟨-, ⟨h_step_51736, ⟨_, h₁'⟩, ⟨_, h₂'⟩, ⟨_, h₃'⟩, _, h_step_31931⟩, hc⟩
    have aux_sym_4494 := aux_sym_3124 hf.card
    funext v
    rcases v with t | t | (t | t) | t | t
    exacts [(congrFun hc t).symm, (h0.2 t).trans (h_step_51736.2 t).symm,
      congrFun (h₁.aux_lem_392 hf.branch (by omega) (aux_sym_4494.mono (by omega)) h0.1 aux_sym_6979 h₁') t,
      congrFun (h₂.aux_lem_392 hf.branch (by omega) (aux_sym_4494.mono (by omega)) h0.1 aux_sym_6979 h₂') t,
      congrFun (h₃.aux_lem_392 hf.branch (by omega) (aux_sym_4494.mono (by omega)) h0.1 aux_sym_6979 h₃') t,
      congrFun (h₄.aux_lem_392 hf.branch (by omega) (aux_sym_4494.mono (by omega)) h0.1 aux_sym_6979 h_step_31931) t]
  refine ((aux_sym_4077 ℂ C.K C.z π.g 2 2 π.N π.s).1.biUnion fun X _ =>
    (aux_lem_169 (aux_sym_7090 X (fun i => c (.inr i)) (33 * π.N ^ 2)) π.M).biUnion fun Q _ => (one X Q).countable).mono ?_
  rintro y ⟨⟨X, e, h1, Q, h2⟩, rfl⟩
  obtain ⟨j, l, l', -, -, hx⟩ := h1.x
  exact Set.mem_biUnion (x := X) ⟨j, l, l', hx⟩ (Set.mem_biUnion (x := Q) h2.1.1 ⟨⟨e, h1⟩, h2, rfl⟩)

end aux_sym_5167.aux_sym_7037.AuxNs1238
