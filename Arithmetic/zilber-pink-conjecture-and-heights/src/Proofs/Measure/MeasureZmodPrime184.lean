module

public import Proofs.Measure.MeasureZmodPrime187

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (dist_eq_lem_155 aux_lem_23983 aux_eq_lem_2134)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4126
export _root_.aux_sym_4249.aux_sym_1256.AuxNs4126 (aux_sym_459 of_dist_lem_8)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4126
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4126
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256 _root_.aux_sym_4249.aux_sym_1256.AuxNs4126
open aux_sym_10020

variable {Γ Δ Θ : Type}

theorem aux_lem_27302 {Γ' : Type} {A : aux_sym_1797 → Γ} {B : aux_sym_1797 → Δ} {Z : aux_sym_1797 → Γ'} (hA : auxDef_10189 A Z)
    (hB : auxDef_10189 B Z) : auxDef_10189 (aux_sym_352 A B) Z :=
  fun _ _ e => Prod.ext (hA _ _ e) (hB _ _ e)

theorem aux_eq_lem_4762 {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense] {A : aux_sym_1797 → Γ}
    {B : aux_sym_1797 → Δ} {Z : aux_sym_1797 → Θ} (hA : Indep A (aux_sym_352 B Z)) (hB : Indep B Z) {a b y d : W.M.F}
    (aux_sym_2268 : AuxNs3846 a) (fa : aux_sym_34 A a) (nb : AuxNs3846 b) (fb : aux_sym_34 B b) (aux_sym_10730 : aux_sym_34 Z y) (fd : aux_sym_34 Z d) :
    (a ⊞₂ b) ⊞₂ (y ⊞₂ d) = (a ⊞₂ y) ⊞₂ (b ⊞₂ d) := by
  have hAB : Indep A B := hA.mono aux_lem_22342 fun _ _ e => (Prod.mk.inj e).1
  exact (dist_eq_lem_155 (hA.aux_lem_58 hB).1 aux_sym_2268 nb ((aux_eq_lem_716 hAB aux_sym_2268 fa fb).2 nb)
    (fa.mono fun _ _ e => (Prod.mk.inj e).1) (fb.mono fun _ _ e => (Prod.mk.inj e).2) aux_sym_10730
    fd).2.2.symm

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n : ℕ} {lam η : ℝ}
  {T : AuxStruct14 W n lam η} {j : ℕ} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

abbrev AuxNs3026 (T : AuxStruct14 W n lam η) (j : ℕ) (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) (s : ℤ) : W.M.F :=
  T.q j (aux_decl_292 E₁ E₂ s) ⊞₂ aux_sym_11024 η lam • T.G j E₂

omit [Fact p.Prime] in
theorem aux_lem_24797 {Z : aux_sym_1797 → Θ} (h₁ : AuxNs2909 E₁) (hi : Indep E₁ (aux_sym_352 E₂ Z)) (s : ℤ) :
    AuxNs2909 (aux_decl_292 E₁ E₂ s) ∧ Indep (aux_decl_292 E₁ E₂ s) (aux_sym_352 E₂ Z) :=
  hi.aux_sym_4519 h₁ fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c.1)

theorem aux_lem_31063 (h : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : ℤ) : AuxNs2909 (aux_sym_352 (aux_decl_292 E₁ E₂ s) E₂) :=
  aux_sym_1069.aux_lem_17925 h
    { toFun := fun x => (x.1 + (s : ZMod (p ^ n)) * x.2, x.2)
      invFun := fun x => (x.1 - (s : ZMod (p ^ n)) * x.2, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }

theorem aux_lem_28657 (hj : j < n) (h : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : ℤ) :
    AuxNs3846 (AuxNs3026 T j E₁ E₂ s) ∧ aux_sym_34 (aux_sym_352 E₁ E₂) (AuxNs3026 T j E₁ E₂ s) := by
  obtain ⟨hL, h₂, hi⟩ := aux_sym_3104.1 (aux_lem_31063 h s)
  have aux_sym_8277 := (T.fld_474 j hj).eqv.aux_sym_35 hL
  have aux_sym_6904 := of_nnreal_lem_478 ((T.aux_sym_10068 j hj.le).eqv.aux_sym_35 h₂) (aux_sym_11024 η lam)
  refine ⟨(aux_eq_lem_716 hi ((T.fld_474 j hj).aux_sym_3123 _ hL) aux_sym_8277 aux_sym_6904).2 (((T.aux_sym_10068 j hj.le).aux_sym_3123 _ h₂).smul _),
    aux_sym_459 (aux_sym_8277.mono fun _ _ e => ?_) (aux_sym_6904.mono fun _ _ e => (Prod.mk.inj e).2)⟩
  simp only [aux_decl_292, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

variable {q : ℕ} [NeZero q] {δ : ℝ} {yo : (aux_sym_1797 → ZMod q) → W.M.F} {X : aux_sym_1797 → ZMod q} {Z : aux_sym_1797 → Θ}

abbrev aux_sym_81 (p n : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ n) := (x.val : ZMod (p ^ n))

theorem dist_le_of_zmod_lem_11 (hj : j < n) (h : AuxStruct242 T j δ yo) (hX : AuxNs2909 X) (hi : Indep X Z)
    {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) (aux_sym_9634 : auxDef_10189 E Z) (h₁ : AuxNs2909 E₁) (h₂ : AuxNs2909 E₂)
    (i₁ : Indep E₁ (aux_sym_352 E₂ (aux_sym_352 X Z))) (i₂ : Indep E₂ (aux_sym_352 X Z)) {g : auxDef_4947}
    (g₁ : aux_decl_574 g E₁ = fun ω => E₁ ω + aux_sym_81 p n (X ω))
    (g₂ : aux_decl_574 g E₂ = fun ω => E₂ ω + E ω) (aux_sym_2350 : aux_decl_574 g (aux_sym_352 X Z) = aux_sym_352 X Z) (s : ℤ) (f : Θ → ℤ)
    {τ κ : ℝ}
    (wrap : aux_sym_297 (fun ω => aux_sym_81 p n (X ω) + s * E ω ≠ aux_sym_81 p n (aux_sym_76 X (fun ω => f (Z ω)) ω)) ≤ τ)
    (mod : ∀ L L', AuxNs2909 L → AuxNs2909 L' → aux_sym_297 (fun ω => L ω ≠ L' ω) ≤ τ →
      dist (T.q j L) (T.q j L') ≤ κ) :
    dist (g • (AuxNs3026 T j E₁ E₂ s ⊞₂ (yo (aux_sym_76 X fun ω => f (Z ω)) ⊞₂ aux_sym_11024 η lam • T.G j E)))
      (AuxNs3026 T j E₁ E₂ s ⊞₂ (yo (aux_sym_76 X fun ω => f (Z ω)) ⊞₂ aux_sym_11024 η lam • T.G j E)) ≤ δ + κ := by
  set V := aux_sym_76 X fun ω => f (Z ω)
  set L := aux_decl_292 E₁ E₂ s
  set L' : aux_sym_1797 → ZMod (p ^ n) := fun ω => L ω + aux_sym_81 p n (V ω)
  set c := aux_sym_11024 η lam
  have hq := T.fld_474 j hj
  have hG := T.aux_sym_10068 j hj.le
  have h_step_33953 : auxDef_10189 E (aux_sym_352 X Z) := fun _ _ e => aux_sym_9634 _ _ (Prod.mk.inj e).2
  obtain ⟨hL, iL⟩ := aux_lem_24797 (s := s) h₁ i₁
  obtain ⟨hV, -⟩ := aux_lem_30143 hX hi f
  have aux_sym_3082 := (h.eqv.aux_sym_35 hV).mono (aux_lem_1050 f)
  have h_step_11178 := of_nnreal_lem_478 ((hG.eqv.aux_sym_35 hE).mono h_step_33953) c
  have h_step_12236 : Indep L V := iL.mono aux_lem_22342 fun _ _ e => aux_lem_1050 f _ _ (Prod.mk.inj e).2
  have aux_sym_3679 : dist (T.q j (aux_decl_574 g L)) (T.q j L') ≤ κ := by
    obtain ⟨hL', -⟩ := h_step_12236.aux_sym_4519 hL fun v => Equiv.addRight (aux_sym_81 p n v)
    refine mod _ _ (hL.aux_decl_574 g) hL' (le_of_eq_of_le (congrArg aux_sym_297 (funext fun ω => propext ?_)) wrap)
    rw [show aux_decl_574 g L = aux_decl_292 (aux_decl_574 g E₁) (aux_decl_574 g E₂) s from rfl, g₁, g₂]
    simp only [L', L, aux_decl_292]
    exact not_congr ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  rw [AuxNs3026, aux_sym_5795, aux_sym_5795, aux_sym_5795, aux_sym_3082 g aux_sym_2350, h_step_11178 g aux_sym_2350, hq.eqv g L hL, smul_comm, hG.eqv g E₂ h₂,
    aux_eq_lem_4762 (aux_sym_2350 ▸ iL.aux_decl_574 g) (aux_sym_2350 ▸ i₂.aux_decl_574 g) (hq.aux_sym_3123 _ (hL.aux_decl_574 g)) (hq.eqv.aux_sym_35 (hL.aux_decl_574 g))
      ((hG.aux_sym_3123 _ (h₂.aux_decl_574 g)).smul c) (of_nnreal_lem_478 (hG.eqv.aux_sym_35 (h₂.aux_decl_574 g)) c) aux_sym_3082 h_step_11178,
    aux_eq_lem_4762 iL i₂ (hq.aux_sym_3123 _ hL) (hq.eqv.aux_sym_35 hL) ((hG.aux_sym_3123 _ h₂).smul c)
      (of_nnreal_lem_478 (hG.eqv.aux_sym_35 h₂) c) aux_sym_3082 h_step_11178, g₂,
    (T.fld_1174 j hj.le).smul c E₂ E (aux_sym_3104.2 ⟨h₂, hE, i₂.mono aux_lem_22342 h_step_33953⟩)]
  refine (dist_lem_19 _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  linarith [dist_triangle (T.q j (aux_decl_574 g L) ⊞₂ yo V) (T.q j L' ⊞₂ yo V) (T.q j L ⊞₂ yo V),
    dist_lem_19 (T.q j (aux_decl_574 g L)) (yo V) (T.q j L') (yo V), dist_self (yo V), h.aux_sym_9054 V hV L hL h_step_12236]

omit [NeZero q] in
theorem dist_le_lem_358 (hj : j < n) (h₁ : AuxNs2909 E₁) (h₂ : AuxNs2909 E₂)
    (i₁ : Indep E₁ (aux_sym_352 E₂ (aux_sym_352 X Z))) (i₂ : Indep E₂ (aux_sym_352 X Z)) {g : auxDef_4947}
    (g₁ : aux_decl_574 g E₁ = fun ω => E₁ ω + aux_sym_81 p n (X ω))
    (aux_sym_3776 : aux_decl_574 g X = X) {u : W.M.F} (hu : aux_sym_34 (aux_sym_352 X Z) u) :
    dist (T.q j (fun ω => E₁ ω + aux_sym_81 p n (X ω)) ⊞₂ aux_decl_921 X u) (T.q j E₁ ⊞₂ aux_decl_921 X u) ≤
      dist (g • (AuxNs3026 T j E₁ E₂ 0 ⊞₂ u)) (AuxNs3026 T j E₁ E₂ 0 ⊞₂ u) := by
  have hq := T.fld_474 j hj
  have hG := T.aux_sym_10068 j hj.le
  have aux_sym_8277 := hq.eqv.aux_sym_35 h₁
  have aux_sym_6904 := of_nnreal_lem_478 (hG.eqv.aux_sym_35 h₂) (aux_sym_11024 η lam)
  have h_step_1828 : aux_sym_34 (aux_sym_352 E₂ (aux_sym_352 X Z)) (aux_sym_11024 η lam • T.G j E₂) :=
    aux_sym_6904.mono fun _ _ e => (Prod.mk.inj e).1
  have aux_sym_4002 : aux_sym_34 (aux_sym_352 E₂ (aux_sym_352 X Z)) u := hu.mono fun _ _ e => (Prod.mk.inj e).2
  have aux_sym_7933 : aux_decl_292 E₁ E₂ 0 = E₁ := funext fun ω => by simp [aux_decl_292]
  have split : aux_decl_921 (aux_sym_352 E₁ X) (AuxNs3026 T j E₁ E₂ 0 ⊞₂ u) = T.q j E₁ ⊞₂ aux_decl_921 X u := by
    rw [AuxNs3026, aux_sym_7933, ← (dist_eq_lem_62 i₁ (hq.aux_sym_3123 _ h₁) aux_sym_8277 h_step_1828 aux_sym_4002).2,
      aux_eq_lem_11515 i₁ (fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1) (hq.aux_sym_3123 _ h₁) aux_sym_8277
        (aux_sym_459 h_step_1828 aux_sym_4002),
      aux_eq_lem_2134 i₂ (fun _ _ e => (Prod.mk.inj e).1) ((hG.aux_sym_3123 _ h₂).smul _) aux_sym_6904 hu]
  have aux_sym_2423 : aux_decl_574 g (aux_sym_352 E₁ X) = aux_sym_352 (fun ω => E₁ ω + aux_sym_81 p n (X ω)) X :=
    funext fun ω => Prod.ext (congrFun g₁ ω) (congrFun aux_sym_3776 ω)
  have h_step_3335 : auxDef_10189 (aux_sym_352 E₁ X) (aux_decl_574 g (aux_sym_352 E₁ X)) := by
    rw [aux_sym_2423]; intro ω ω' e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (by simpa only [e₂, add_left_inj] using e₁) e₂
  have back : auxDef_10189 (aux_decl_574 g (aux_sym_352 E₁ X)) (aux_sym_352 E₁ X) := by rw [aux_sym_2423]; intro ω ω' e; simp_all
  have aux_sym_864 := dist_le_lem_225 h_step_3335 back (AuxNs3026 T j E₁ E₂ 0 ⊞₂ u)
  rwa [split, aux_sym_5795, hq.eqv g E₁ h₁, g₁, aux_lem_12094 X u g aux_sym_3776] at aux_sym_864

theorem of_zmod_dist_lem_3 (hj : j < n) (h : AuxStruct242 T j δ yo) (hX : AuxNs2909 X) (hi : Indep X Z)
    {ε : Θ → ZMod (p ^ n)} (hE : AuxNs2909 fun ω => ε (Z ω)) {ι : Type} [Fintype ι] (c : ι → ℤ)
    (f : ι → Θ → ℤ) {y : W.M.F}
    {L : AuxNs2646 W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} (hν : ∀ i, ν i = c i)
    {ϑ R τ τ' κ D : ℝ} {u : W.M.F} (hu : aux_sym_34 (aux_sym_352 X Z) u)
    (hs : AuxNs55 L ν ϑ R τ D (aux_sym_352 X Z) (fun i => yo (aux_sym_76 X fun ω => f i (Z ω)) ⊞₂ y) u)
    (hy : dist y (aux_sym_11024 η lam • T.G j fun ω => ε (Z ω)) ≤ τ) {a : ℝ≥0} (ha : (a : ℝ) ≤ R)
    (clip : ∀ E₁ E₂ s, AuxNs2909 (aux_sym_352 E₁ E₂) → dist (AuxNs3026 T j E₁ E₂ s) ((AuxNs3026 T j E₁ E₂ s).aux_decl_133 a) ≤ τ)
    (aux_sym_5632 : ∀ E₁ E₂, AuxNs2909 (aux_sym_352 E₁ E₂) → ∃ χ : aux_sym_6440 L.S, aux_sym_740 χ R ∧ L.integralEnnrealNnrealDef χ ≠ ∞ ∧
      ϑ * (L.integralEnnrealNnrealDef χ).toReal ≤ 1 ∧
      ∀ s : ℤ, dist (L.aux_sym_7362 (s : AlgebraicClosure (ZMod p)) χ) (AuxNs3026 T j E₁ E₂ s) ≤ 3)
    (wrap : ∀ i, aux_sym_297 (fun ω => aux_sym_81 p n (X ω) + c i * ε (Z ω) ≠
      aux_sym_81 p n (aux_sym_76 X (fun ω => f i (Z ω)) ω)) ≤ τ')
    (mod : ∀ L L', AuxNs2909 L → AuxNs2909 L' → aux_sym_297 (fun ω => L ω ≠ L' ω) ≤ τ' →
      dist (T.q j L) (T.q j L') ≤ κ) (X' : aux_sym_1797 → ZMod q) (hX' : AuxNs2909 X') :
    AuxNs1023 (δ + κ + 4 * τ + D) (T.q j) X' (aux_sym_81 p n) (auxDef_13770 X (aux_decl_921 X u) X') := by
  obtain ⟨F, hF, h_step_43354⟩ := aux_lem_9289 (ZMod (p ^ n) × ZMod (p ^ n)) (hX.1.aux_sym_352 hi.2.1)
  set F₁ : aux_sym_1797 → ZMod (p ^ n) := fun ω => (F ω).1
  set F₂ : aux_sym_1797 → ZMod (p ^ n) := fun ω => (F ω).2
  have hF' : AuxNs2909 (aux_sym_352 F₁ F₂) := hF
  have h_step_3008 : Indep (aux_sym_352 F₁ F₂) (aux_sym_352 X Z) := h_step_43354
  obtain ⟨h₁, h₂, h₁₂⟩ := aux_sym_3104.1 hF'
  have i₁ : Indep F₁ (aux_sym_352 F₂ (aux_sym_352 X Z)) := (h_step_3008.symm.aux_lem_58 h₁₂).2.mono aux_lem_22342
    fun _ _ e => Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1
  have i₂ : Indep F₂ (aux_sym_352 X Z) := h_step_3008.mono (fun _ _ e => (Prod.mk.inj e).2) aux_lem_22342
  obtain ⟨g, aux_sym_10862, aux_sym_2350⟩ := aux_lem_23983 hF' h_step_3008 fun v => Equiv.addRight (aux_sym_81 p n v.1, ε v.2)
  have g₁ : aux_decl_574 g F₁ = fun ω => F₁ ω + aux_sym_81 p n (X ω) :=
    funext fun ω => congrArg Prod.fst (congrFun aux_sym_10862 ω)
  have g₂ : aux_decl_574 g F₂ = fun ω => F₂ ω + ε (Z ω) := funext fun ω => congrArg Prod.snd (congrFun aux_sym_10862 ω)
  obtain ⟨χ, hχ, fin, dg, aux_sym_3679⟩ := aux_sym_5632 F₁ F₂ hF'
  set G := aux_sym_11024 η lam • T.G j fun ω => ε (Z ω)
  have move := hs F (fun i => AuxNs3026 T j F₁ F₂ (c i)) (fun i => (AuxNs3026 T j F₁ F₂ (c i)).aux_decl_133 a)
    (AuxNs3026 T j F₁ F₂ 0) χ g (δ + κ + 4 * τ) hF h_step_43354
    (fun i => ⟨(aux_lem_28657 hj hF' _).1, (aux_lem_28657 hj hF' _).2, (of_nnreal_lem_88 a _).mono ha,
      by rw [dist_comm]; exact clip F₁ F₂ (c i) hF'⟩)
    (aux_lem_28657 hj hF' 0).1 (aux_lem_28657 hj hF' 0).2 hχ fin dg (fun i => by rw [hν]; exact aux_sym_3679 (c i))
    (by have := aux_sym_3679 0; rwa [Int.cast_zero] at this) fun i => by
      beta_reduce
      set V := yo (aux_sym_76 X fun ω => f i (Z ω))
      set x := AuxNs3026 T j F₁ F₂ (c i)
      linarith [dist_le_lem_183 g (x.aux_decl_133 a ⊞₂ (V ⊞₂ y)) (x ⊞₂ (V ⊞₂ G)), dist_self V,
        dist_lem_19 (x.aux_decl_133 a) (V ⊞₂ y) x (V ⊞₂ G), dist_lem_19 V y V G, dist_comm x (x.aux_decl_133 a),
        clip F₁ F₂ (c i) hF', dist_le_of_zmod_lem_11 hj h hX hi hE (fun _ _ e => congrArg ε e) h₁ h₂ i₁ i₂ g₁ g₂
          aux_sym_2350 (c i) (f i) (wrap i) mod]
  obtain ⟨eqv, self⟩ := aux_eq_lem_10563 hX (aux_lem_12094 X u)
  refine of_dist_lem_8 (T.fld_474 j hj).eqv eqv (E := F₁)
    (aux_sym_3104.2 ⟨h₁, hX, i₁.mono aux_lem_22342 fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩)
    ?_ X' hX'
  rw [self]
  linarith [dist_le_lem_358 (T := T) hj h₁ h₂ i₁ i₂ g₁ (congrArg (Prod.fst ∘ ·) aux_sym_2350) hu]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4126
