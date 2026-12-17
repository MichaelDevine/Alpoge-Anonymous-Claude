import Proofs.MvPolynomial.MvpolyComplexDist2
import Proofs.Metric.ComplexDistFinset2
import Proofs.Complex.ComplexLe4
import Proofs.MvPolynomial.MvpolyMatrixFinrank23
import Proofs.MvPolynomial.MvpolyMatrixDetLe39
import Proofs.General.AuxLeLemmas205
import Proofs.General.AuxLeLemmas198

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.C.AuxNs5923
open aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218 MvPolynomial Metric aux_sym_6671.aux_sym_2902.aux_sym_6279
open aux_sym_4729 (A aux_sym_6058 aux_sym_2788 aux_sym_6687 AuxStruct114 aux_sym_8270)
open aux_sym_4729.AuxNs4961 (aux_sym_255 aux_sym_2745 aux_sym_151 up)
open AuxNs1671.N (AuxStruct249 aux_sym_3505 aux_decl_1005 aux_iff_lem_1993 complex_dist_mem_lem_11)
open AuxNs1671.J (aux_sym_4775 aux_sym_6691 aux_eq_lem_15091)
open aux_sym_6671.N.AuxNs1064 (aux_sym_3129)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r g' r' M k e N R R' : ℕ} {B : AuxNs6218 g} {B' : AuxNs6218 g'} {F : ℕ → ℕ} {S : aux_sym_10109} {D : AuxStruct54}

theorem aux_sym_60 {σ τ : Type} (s : σ → τ ⊕ ℂ) (P : MvPolynomial σ ℂ) : ∃ P' : MvPolynomial τ ℂ, P'.totalDegree ≤ P.totalDegree ∧
    ∀ w w', (∀ i, (s i).elim w id = w' i) → eval w P' = eval w' P := by
  refine ⟨bind₁ (fun i => (s i).elim MvPolynomial.X C) P, (aux_sym_2832.aux_sym_3964.mvpoly_le_of_complex_lem_13 (b := 1) le_rfl fun i => ?_).trans_eq (mul_one _), fun w w' h =>
    (eval₂Hom_bind₁ (RingHom.id ℂ) w _ P).trans (congrArg (eval · P) (funext fun i => .trans ?_ (h i)))⟩
  · cases s i
    exacts [(totalDegree_X _).le, (totalDegree_C _).trans_le zero_le_one]
  · cases s i
    exacts [eval_X _, eval_C _]
theorem aux_lem_30134 (h : aux_sym_2788 D R) (l : R ≤ R') : aux_sym_2788 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := h.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem aux_lem_4814 (h : aux_sym_8460 B R) (l : R ≤ R') : aux_sym_8460 B R' :=
  ⟨aux_lem_30134 h.1 l, aux_lem_30134 h.2.1 l, aux_lem_30134 h.2.2.1 l, fun i j k =>
    let ⟨P, a, b, c, d⟩ := h.2.2.2 i j k; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem aux_lem_18386 (a : AuxStruct182) {y} (h : aux_sym_6687 D R y) (b : aux_sym_6058 R) (l : R ≤ R') : aux_sym_6687 D R' y := by
  obtain ⟨P, s, m, χ, w⟩ := h
  have p : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) b)
  have q : (R : ℝ) ≤ R' := Nat.cast_le.2 l
  exact ⟨P, fun i j => ⟨(s i j).1.trans (Int.ofNat_le.2 l), (s i j).2.trans (Int.ofNat_le.2 l)⟩, m, χ,
    (a.G.f.fld_92 _ Unit _ _ χ (one_div_pos.2 p) w).1 _ (one_div_pos.2 (p.trans_le q)) (one_div_le_one_div_of_le p q)⟩
theorem aux_lem_25443 (a : AuxStruct182) (aux_sym_1009 : aux_sym_9078.N.aux_sym_7693) (aux_sym_8744 : AuxStruct114 F) (b : aux_sym_6058 R) (l : g + r ≤ R) {T : aux_sym_9078.aux_sym_3628 (g + r)} (h : AuxNs893.auxDef_5027 T) : aux_sym_2832.auxDef_12497 (1 / F R) T := by
  have p : (0 : ℝ) < aux_sym_9078.N.aux_sym_27 g := by unfold aux_sym_9078.N.aux_sym_27; positivity
  have q : (aux_sym_9078.N.aux_sym_27 g : ℝ) ≤ F R := Nat.cast_le.2 ((AuxNs893.S.aux_lem_17724 b (le_self_add.trans l)).trans (aux_le_lem_461 (m := 0) aux_sym_8744 b le_rfl))
  exact ⟨h.1, (a.G.f.fld_268 _).2.1 _ _ _ (one_div_pos.2 (p.trans_le q)) (one_div_le_one_div_of_le p q) ((aux_sym_1009 g).2 _ h.2.1), h.2.2⟩
theorem aux_sym_10951 (aux_sym_8744 : AuxStruct114 F) (b : aux_sym_6058 k) (h1 : g + r ≤ k) (h2 : B.E.n ≤ k) : ∃ m, (∀ U (T : aux_sym_9078.aux_sym_3628 (g + r)), aux_sym_2832.aux_sym_5170 U T < m ∧ aux_sym_2832.aux_sym_10299 U T < m) ∧
    (m + m + 2) * 3 ≤ F k ∧ Fintype.card (AuxNs1671.N.aux_sym_6119 B r) ≤ F k ∧ m * m * (F (F k) * k) ≤ F (F (F k)) := by
  have m1 : 4 * ((g + r) * (g + r)) + 1 ≤ A 3 k := aux_sym_4729.AuxNs4961.ad b (aux_sym_255 b (aux_sym_2745 b (by norm_num)) (aux_sym_255 b (j := 0) h1 h1)) (aux_sym_2745 b (by norm_num))
  have aux_sym_1112 := aux_sym_255 b (aux_sym_4729.AuxNs4961.ad b (j := 0) h1 h1) (aux_sym_4729.AuxNs4961.ad b (j := 0) h1 h1)
  have l1 := (aux_lt_lem_777 aux_sym_8744 k).le
  have aux_sym_1247 := (aux_lt_lem_777 aux_sym_8744 (F k)).le
  have aux_sym_6691 : aux_sym_6058 (F (F k)) := b.trans (l1.trans aux_sym_1247)
  have aux_sym_9946 := ((up m1).trans (aux_sym_8744.le k)).trans aux_sym_1247
  refine ⟨4 * ((g + r) * (g + r)) + 1, fun U T => ?_, (up (aux_sym_255 b (aux_sym_4729.AuxNs4961.ad b (aux_sym_4729.AuxNs4961.ad b m1 m1) (aux_sym_2745 b (a := 2) (by norm_num)))
    (aux_sym_2745 b (a := 3) (by norm_num)))).trans (aux_sym_8744.le k), le_trans ?_
    ((up (aux_sym_4729.AuxNs4961.ad b (aux_sym_255 b aux_sym_1112 aux_sym_1112) (aux_sym_255 b (aux_sym_151 h2) (aux_sym_151 h2)))).trans (aux_sym_8744.le k)),
    (up (aux_sym_255 aux_sym_6691 (aux_sym_255 aux_sym_6691 (j := 0) aux_sym_9946 aux_sym_9946) (aux_sym_255 aux_sym_6691 (j := 0) le_rfl (l1.trans aux_sym_1247)))).trans (aux_sym_8744.le _)⟩
  · have aux_sym_6612 : aux_sym_2832.aux_sym_5170 U T ≤ (g + r) * (g + r) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix])
    have r1 : aux_sym_2832.aux_sym_10299 U T ≤ 4 * ((g + r) * (g + r)) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix]; ring_nf; rfl)
    omega
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, le_refl]

structure aux_sym_3340 (j : B.P r → B'.P r') : Prop where
  mem : ∀ x ∈ B.X r, j x ∈ B'.X r'
  inj : Function.Injective j
  co : ∀ i', ∃ o : _ ⊕ ℂ, ∀ x ∈ B.X r, aux_decl_368 (j x) i' = o.elim (aux_decl_368 x) id
  back : ∀ i, ∃ i', ∀ x ∈ B.X r, aux_decl_368 (j x) i' = aux_decl_368 x i
theorem complex_dist_mem_lem_6 {x : ℂ → B.P r} (h : AuxNs4853 x) : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ B.X r := fun t m => ⟨h.1.2 t m, h.2.2.1 t m⟩
theorem aux_sym_3340.aux_sym_8474 {j : B.P r → B'.P r'} (h : aux_sym_3340 j) {x : ℂ → B.P r} (u : AuxNs4853 x) : AuxNs4853 fun t => j (x t) := by
  have o : aux_sym_9078.aux_sym_8435 fun t => aux_decl_368 (j (x t)) := fun i => by
    obtain ⟨(c | c) | c, w⟩ := h.co i
    exacts [(u.1.1 c).congr fun t m => w _ (complex_dist_mem_lem_6 u t m), (u.2.1 c).congr fun t m => w _ (complex_dist_mem_lem_6 u t m),
      (differentiableOn_const c).congr fun t m => w _ (complex_dist_mem_lem_6 u t m)]
  exact ⟨⟨fun i => o (.inl i), fun t m => (h.mem _ (complex_dist_mem_lem_6 u t m)).1⟩, fun i => o (.inr i), fun t m => (h.mem _ (complex_dist_mem_lem_6 u t m)).2,
    u.2.2.2.imp fun t m => ⟨m.1, h.inj.ne m.2⟩⟩
theorem aux_lem_3661 : aux_sym_3340 fun x : B.P r => x := ⟨fun _ => id, fun _ _ => id, fun i => ⟨.inl i, fun _ _ => rfl⟩, fun i => ⟨i, fun _ _ => rfl⟩⟩
variable (a : AuxStruct182) (b : AuxStruct44)
include a b
theorem aux_lem_17492 {B₂ : AuxNs6218 (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : aux_sym_2902.auxDef_688 e) {s : B.P r} (hs : s ∈ B.X r) : aux_sym_3340 (aux_sym_4775 e s) := by
  have k : ∀ i, ∀ x ∈ B.X r, aux_decl_368 (aux_sym_4775 e s x) (.inr (e i)) = Sum.elim (B.D.co B.D.y₀ s.2) (B.D.co B.D.y₀ x.2) i := fun i x m => by
    change B₂.D.co B₂.D.y₀ (aux_sym_5035 e s.2 x.2) (e i) = _
    rw [aux_eq_lem_15168 q, aux_eq_lem_3846 q b.ch aux_sym_3129 hs.2 aux_sym_3129 m.2, aux_eq_lem_15578]
  have k' : ∀ i j, ∀ x ∈ B.X r, aux_decl_368 (aux_sym_4775 e s x) (.inl (aux_sym_2832.aux_sym_6586 g r g r i, aux_sym_2832.aux_sym_6586 g r g r j)) = Matrix.fromBlocks s.1 0 0 x.1 i j :=
    fun i j x _ => by simp [aux_decl_368, aux_sym_2832.aux_sym_261, aux_sym_4775, aux_sym_2832.aux_sym_2836]
  refine ⟨fun x m => ⟨((a.l.fld_172 g r g r).1 _ _).1.2 ⟨hs.1, m.1⟩, (q.2.1 _ _).2 ⟨hs.2, m.2⟩⟩, fun x y h => Prod.ext
    ((aux_eq_lem_15091 s.1 x.1).symm.trans ((congrArg (fun z => aux_sym_6691 z.1) h).trans (aux_eq_lem_15091 _ _))) ((aux_eq_lem_14707 (e := e) s.2 x.2).symm.trans
      ((congrArg (fun z i => z.2 (e (.inr i))) h).trans (aux_eq_lem_14707 (e := e) s.2 y.2))), ?_, ?_⟩
  · rintro (⟨i, j⟩ | i)
    · obtain ⟨i | i, rfl⟩ := (aux_sym_2832.aux_sym_6586 g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (aux_sym_2832.aux_sym_6586 g r g r).surjective j
      exacts [⟨.inr _, k' _ _⟩, ⟨.inr 0, k' _ _⟩, ⟨.inr 0, k' _ _⟩, ⟨.inl (.inl (i, j)), k' _ _⟩]
    · obtain ⟨i | i, rfl⟩ := e.surjective i
      exacts [⟨.inr (B.D.co B.D.y₀ s.2 i), k _⟩, ⟨.inl (.inr i), k _⟩]
  · rintro (⟨i, j⟩ | i)
    exacts [⟨_, k' (.inr i) (.inr j)⟩, ⟨_, k (.inr i)⟩]

variable (l1 : finrankDef_40) (rel : auxDef_3761) (aux_sym_8744 : AuxStruct114 F) {κ β : Type} {θ : aux_sym_3583 B.D.n ℝ → κ → ℂ} {𝔉 : aux_sym_3583 B.D.n ℝ → Prop}
include l1 rel aux_sym_8744
theorem aux_sym_216 (aux_sym_1247 : convexMvpolyDetDef) {j : B.P r → B'.P r'} (aux_sym_9735 : aux_sym_3340 j) (aux_sym_6869 : aux_sym_6058 k) (raw : auxDef_232 r M B θ 𝔉 (F k) (F (F k))) (h1 : g' + r' ≤ k)
    (h2 : B'.E.n ≤ k) {T : Finset (B.P r)} {l : B.P r → B'.L r'} {f : β → MvPolynomial (aux_sym_2832.aux_sym_3063 g r M × κ) ℂ} (e0 : 0 < e) (e1 : e ≤ k)
    (n1 : 1 ≤ N) (hf : ∀ i, aux_sym_3620.AuxNs781 Set.univ (F k) (f i)) (hT : ∀ p ∈ T, AuxNs893.auxDef_5027 p.1 ∧ 𝔉 p.2 ∧ p ∈ B.X r ∧ aux_sym_7570 (l p) (j p) ∧
      (∀ i, eval (aux_sym_2838 (aux_sym_2832.co M) θ p) (f i) = 0) ∧ ∃ v, AuxStruct249 (l p) (k * N ^ k) v) (hc : F (F (F k)) * (N : ℝ) ^ (1 / (e : ℝ)) < T.card) :
    ∃ p ∈ T, ∃ p' ∈ T, ∃ x : ℂ → B.P r, AuxNs4853 x ∧ x 0 = p ∧ j p ∈ aux_sym_179 (l p') (j p') ∧
      (∀ t ∈ ball (0 : ℂ) 1, ∀ i, eval (aux_sym_2838 (aux_sym_2832.co M) θ (x t)) (f i) = 0) ∧ ∀ 𝔨, aux_sym_5787 𝔨 (j p) → (∀ t ∈ ball (0 : ℂ) 1, j (x t) ∈ aux_sym_179 𝔨 (j p)) →
        aux_sym_9078.mvpolyComplexDistDef_12 (1 + aux_sym_5355 (𝔨 ⊓ l p') (j p)) fun t => aux_decl_368 (x t) := by
  obtain ⟨m, hm, m1, aux_sym_1112, aux_sym_9946⟩ := aux_sym_10951 aux_sym_8744 aux_sym_6869 h1 h2
  obtain ⟨μ, T', s1, s2, aux_sym_7098⟩ := aux_sym_2832.N.aux_sym_6291 (fun _ : Fin m × Fin m => ((F (F k) * k : ℕ) : ℝ)) (fun μ p => aux_decl_1005 (l p) (j p) = (μ.1.1, μ.2.1))
    (fun p _ => ⟨(⟨_, (hm _ _).1⟩, ⟨_, (hm _ _).2⟩), rfl⟩) (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; exact_mod_cast aux_sym_9946) (by positivity)) hc)
  obtain ⟨L, Q, aux_sym_1323, aux_sym_1492⟩ := rel g' r' B' (μ.1.1, μ.2.1)
  choose o ho using aux_sym_9735.co
  choose w hw using aux_sym_9735.back
  choose Q' u1 aux_sym_8753 using fun i => aux_sym_60 (τ := AuxNs1671.N.aux_sym_6119 B' r' ⊕ aux_sym_2832.AuxNs119 (g + r) ⊕ Fin B.D.n)
    (Sum.elim (fun i => .inl (.inl i)) fun i => (o i).map .inr id) (Q i)
  have aux_sym_10939 : ∀ d, ∀ x ∈ B.X r, (∀ i, eval (Sum.elim d (aux_decl_368 x)) (Q' i) = 0) ↔ aux_sym_3505 (μ.1.1, μ.2.1) d (j x) := fun d x m =>
    (forall_congr' fun i => by
      rw [aux_sym_8753 i _ (Sum.elim d (aux_decl_368 (j x))) (Sum.rec (fun _ => rfl) fun c => by
        rw [Sum.elim_inr, Sum.elim_inr, ho c x m]; cases o c <;> rfl)]).trans (aux_sym_1492 d _ (aux_sym_9735.mem x m))
  choose! v aux_sym_6589 using fun p m => (hT p m).2.2.2.2.2
  have aux_sym_5270 : 0 < k := lt_of_lt_of_le (by norm_num) aux_sym_6869
  have aux_sym_5336 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 aux_sym_5270
  have aux_sym_5555 : (1 : ℝ) ≤ (k * e : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos aux_sym_5270 e0)
  obtain ⟨_, hp, p', hp', x, d, r1, r2, rfl, aux_sym_1252, aux_sym_8663, aux_sym_1726⟩ := raw (k * e) _ L β (k * N ^ k) T' v f Q' (Nat.mul_pos aux_sym_5270 e0)
    ((up (aux_sym_255 aux_sym_6869 (j := 0) le_rfl e1)).trans (aux_sym_8744.le k)) aux_sym_1112 (one_le_mul_of_one_le_of_one_le aux_sym_5336 (one_le_pow₀ (Nat.one_le_cast.2 n1))) hf
    (fun i => (u1 i).trans ((aux_sym_1323 i).trans (le_trans (by have := μ.1.2; have := μ.2.2; dsimp only; omega) m1))) (fun p m =>
      let ⟨t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739, _⟩ := hT p (s1 m)
      ⟨t1, t2, aux_sym_9739, (aux_sym_10939 _ p aux_sym_9222).2 (s2 p m ▸ (aux_iff_lem_1993 a b (aux_sym_6589 p (s1 m)) aux_sym_8421 (aux_sym_9735.mem p aux_sym_9222)).2 aux_sym_8421), (aux_sym_6589 p (s1 m)).aux_sym_2926⟩) (lt_of_le_of_lt (by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg,
        show (k : ℝ) * (1 / (k * e : ℕ)) = 1 / e by push_cast; field_simp, Nat.cast_mul (F _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le aux_sym_5336
        ((div_le_one (by linarith)).2 aux_sym_5555)).trans_eq (Real.rpow_one _)) (by positivity)) (Nat.cast_nonneg _)) aux_sym_7098)
  obtain ⟨t1, t2⟩ := complex_dist_mem_lem_11 a b l1 aux_sym_1247 (aux_sym_6589 p' (s1 hp')) (hT p' (s1 hp')).2.2.2.1 (aux_sym_9735.aux_sym_8474 r1) r2 aux_sym_1252 aux_sym_8663 fun t m =>
    (s2 p' hp').symm ▸ (aux_sym_10939 _ _ (complex_dist_mem_lem_6 r1 t m)).1 (aux_sym_1726 t m).2
  exact ⟨_, s1 hp, p', s1 hp', x, r1, rfl, t1, fun t m => (aux_sym_1726 t m).1, fun 𝔨 n s i => (t2 𝔨 n s (w ∘ i)).imp fun P h => ⟨h.1, fun t m =>
    (congrArg (eval · P) (funext fun c => (hw (i c) _ (complex_dist_mem_lem_6 r1 t m)).symm)).trans (h.2 t m)⟩⟩
omit a b l1 rel in
theorem aux_sym_212 (rw : auxDef_8680 F S) (lv : AuxNs893.AuxNs34 6 g M) {i : aux_sym_6119 g M} (aux_sym_8806 : aux_sym_9622 i R) : R + R ≤ F R ∧ F R ≤ F (F R) ∧ R ≤ F (F (F R)) ∧
    (F (F (F (F (F R)))) : ℝ) ≤ aux_sym_8270 F R ∧ auxDef_232 i.r M i.B ((S.C i.B.D).θ M) (aux_sym_6687 i.B.D (F (F (F R)))) (F (F (F R))) (F (F (F (F R)))) := by
  have l : R ≤ F (F (F R)) := aux_le_lem_8743 (m := 0) (n := 3) aux_sym_8744 (by norm_num) R
  exact ⟨(up (aux_sym_4729.AuxNs4961.ad aux_sym_8806.2.1.1 (j := 0) le_rfl le_rfl)).trans (aux_sym_8744.le R), (aux_lt_lem_777 aux_sym_8744 _).le, l, Nat.cast_le.2 (aux_le_lem_8743 (m := 5) (n := 99) aux_sym_8744 (by norm_num) R),
    rw g M lv _ _ _ ⟨aux_sym_8806.1.1.1.trans l, aux_sym_8806.1.1.2.trans l⟩ (aux_lem_30134 aux_sym_8806.2.1 l)⟩
variable (aux_sym_1009 : aux_sym_9078.N.aux_sym_7693) (rw : auxDef_8680 F S) (dt : auxDef_9702 F)
include aux_sym_1009 rw dt
theorem aux_lem_28572 (aux_sym_1247 : convexMvpolyDetDef) : auxDef_13299 (aux_sym_8270 F) S := fun g M lv i _ R aux_sym_8806 e β N T l f e0 e1 n1 hf hT hc => by
  obtain ⟨s1, s2, aux_sym_7098, aux_sym_9858, aux_sym_4813⟩ := aux_sym_212 aux_sym_8744 rw lv aux_sym_8806
  have aux_sym_8675 := aux_sym_8806.2.1.1
  have h1 := aux_sym_8806.1.1.2
  have h2 := aux_sym_8806.2.2.2.1.2.1.1
  exact aux_sym_216 a b l1 rel aux_sym_8744 aux_sym_1247 aux_lem_3661 (aux_sym_8675.trans (by omega)) aux_sym_4813 (by omega) (by omega) e0 (by omega) n1
    (fun k => ⟨(hf k).1.imp fun _ h => ⟨h.1.trans aux_sym_7098, h.2⟩, (hf k).2⟩) (fun p m =>
      let ⟨t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739⟩ := hT p m
      ⟨t1, aux_lem_18386 a t2 aux_sym_8675 aux_sym_7098, ⟨t1.1, t2.choose_spec.2.1⟩, aux_sym_9222, aux_sym_9739, dt g _ _ _ (by omega) (aux_lem_4814 aux_sym_8806.2 (by omega)) N _ p n1 (aux_lem_25443 a aux_sym_1009 aux_sym_8744 aux_sym_8675 h1 t1)
        (aux_lem_18386 a t2 aux_sym_8675 (by omega)) aux_sym_9222 aux_sym_8421⟩) ((mul_le_mul_of_nonneg_right aux_sym_9858 (by positivity)).trans_lt hc)
theorem aux_sym_10088 (aux_sym_1247 : convexMvpolyDetDef) (aux_sym_3555 : C.auxDef_9317 F) : mvpolyComplexDistDef_9 (aux_sym_8270 F) S := fun g M lv i _ R aux_sym_8806 B₂ e₂ s q aux_sym_6198 aux_sym_7167 aux_sym_4350 e β N T l f e0 e1 n1 hf hT hc => by
  obtain ⟨s1, s2, aux_sym_7098, aux_sym_9858, aux_sym_4813⟩ := aux_sym_212 aux_sym_8744 rw lv aux_sym_8806
  have aux_sym_8675 := aux_sym_8806.2.1.1
  have h1 := aux_sym_8806.1.1.2
  have h2 := aux_sym_6198.2.2.1.2.1.1
  exact aux_sym_216 a b l1 rel aux_sym_8744 aux_sym_1247 (aux_lem_17492 a b q ⟨aux_sym_7167.1, aux_sym_4350.choose_spec.2.1⟩) (aux_sym_8675.trans (by omega)) aux_sym_4813 (by omega) (by omega) e0 (by omega) n1
    (fun k => ⟨(hf k).1.imp fun _ h => ⟨h.1.trans aux_sym_7098, h.2⟩, (hf k).2⟩) (fun p m =>
      let ⟨t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739⟩ := hT p m
      ⟨t1, aux_lem_18386 a t2 aux_sym_8675 aux_sym_7098, ⟨t1.1, t2.choose_spec.2.1⟩, aux_sym_9222, aux_sym_9739, dt _ _ _ _ (by omega) (aux_lem_4814 aux_sym_6198 (by omega)) N _ (aux_sym_4775 e₂ s p) n1
        (((a.l.fld_172 g _ g _).1 _ _).2.1 _ (aux_lem_25443 a aux_sym_1009 aux_sym_8744 aux_sym_8675 h1 aux_sym_7167) (aux_lem_25443 a aux_sym_1009 aux_sym_8744 aux_sym_8675 h1 t1)) (aux_sym_3555.1 _ _ _ e₂ R _ _ q aux_sym_8806.2.1 aux_sym_8806.2.1 aux_sym_4350 t2) aux_sym_9222 aux_sym_8421⟩)
    ((mul_le_mul_of_nonneg_right aux_sym_9858 (by positivity)).trans_lt hc)
theorem aux_sym_6931 (fx : auxDef_13348) : auxDef_8218 (aux_sym_8270 F) S := fun g M lv i _ R aux_sym_8806 l V T ⟨𝒢, hf, hV⟩ hT hc => by
  subst hV
  obtain ⟨s1, s2, aux_sym_7098, aux_sym_9858, aux_sym_4813⟩ := aux_sym_212 aux_sym_8744 rw lv aux_sym_8806
  have aux_sym_8675 := aux_sym_8806.2.1.1
  have h1 := aux_sym_8806.1.1.2
  have h2 := aux_sym_8806.2.2.2.1.2.1.1
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hc)
  obtain ⟨t1, t2, aux_sym_9222, -⟩ := hT p hp
  obtain ⟨N, sz⟩ := (fx g _ _).1 l p (((l1 g _ _).2 _ _).1 aux_sym_9222).1
  obtain ⟨v, aux_sym_6589⟩ := dt g _ _ _ (by omega) (aux_lem_4814 aux_sym_8806.2 (by omega)) N l p (sz.2.elim fun _ h => h.2.1.trans_le h.1) (aux_lem_25443 a aux_sym_1009 aux_sym_8744 aux_sym_8675 h1 t1)
    (aux_lem_18386 a t2 aux_sym_8675 (by omega)) aux_sym_9222 sz
  obtain ⟨m, hm, m1, -⟩ := aux_sym_10951 (B := i.B) (r := i.r) (k := F (F R)) aux_sym_8744 (aux_sym_8675.trans (by omega)) (by omega) (by omega)
  obtain ⟨L, Q, aux_sym_1323, aux_sym_1492⟩ := rel g i.r i.B (aux_decl_1005 l p)
  choose Q' u1 aux_sym_8753 using fun c => aux_sym_60 (τ := Empty ⊕ aux_sym_2832.AuxNs119 (g + i.r) ⊕ Fin i.B.D.n)
    (Sum.elim (fun c => .inr (v c : ℂ)) fun c => .inl (.inr c)) (Q c)
  have aux_sym_10939 : ∀ d, ∀ x ∈ i.B.X i.r, (∀ c, eval (Sum.elim d (aux_decl_368 x)) (Q' c) = 0) ↔ aux_sym_7570 l x := fun d x m =>
    ((forall_congr' fun c => by rw [aux_sym_8753 c _ (Sum.elim (fun c => (v c : ℂ)) (aux_decl_368 x)) (Sum.rec (fun _ => rfl) fun _ => rfl)]).trans
      (aux_sym_1492 _ x m)).trans (aux_iff_lem_1993 a b aux_sym_6589 aux_sym_9222 m)
  obtain ⟨_, hp, -, -, x, d, r1, -, rfl, -, -, aux_sym_1726⟩ := aux_sym_4813 1 Empty L 𝒢 1 T (fun _ => Empty.elim) Subtype.val Q' one_pos
    (le_trans (le_trans (by norm_num) aux_sym_8675) aux_sym_7098) (by simp) le_rfl (fun k => ⟨(hf _ k.2).1.imp fun _ h => ⟨h.1.trans aux_sym_7098, h.2⟩, (hf _ k.2).2⟩)
    (fun c => (u1 c).trans ((aux_sym_1323 c).trans (le_trans (Nat.mul_le_mul_right 3 (Nat.add_le_add_right
      (Nat.add_le_add (hm _ _).1.le (hm _ _).2.le) 2)) m1))) (fun p m =>
      let ⟨t1, t2, aux_sym_9222, aux_sym_8421⟩ := hT p m
      ⟨t1, aux_lem_18386 a t2 aux_sym_8675 aux_sym_7098, fun k => aux_sym_8421.2 _ k.2, (aux_sym_10939 _ p aux_sym_8421.1).2 aux_sym_9222, fun c => c.elim⟩) (by
      rw [Real.one_rpow, mul_one]
      exact ((Nat.cast_le.2 (aux_lt_lem_777 aux_sym_8744 _).le).trans aux_sym_9858).trans_lt (Nat.cast_lt.2 hc))
  exact ⟨x, r1, hp, fun t m => ⟨⟨complex_dist_mem_lem_6 r1 t m, fun P k => (aux_sym_1726 t m).1 ⟨P, k⟩⟩, (aux_sym_10939 _ _ (complex_dist_mem_lem_6 r1 t m)).1 (aux_sym_1726 t m).2⟩⟩
omit rel aux_sym_8744 rw dt in
theorem aux_lem_7228 (aux_sym_1247 : convexMvpolyDetDef) (F : ℕ → ℕ) (S : aux_sym_10109) : aux_decl_950 F S := fun rel aux_sym_8744 rw aux_sym_3555 dt =>
  ⟨aux_lem_28572 a b l1 rel aux_sym_8744 aux_sym_1009 rw dt aux_sym_1247, aux_sym_10088 a b l1 rel aux_sym_8744 aux_sym_1009 rw dt aux_sym_1247 aux_sym_3555⟩
end AuxNs5875.C.AuxNs5923
