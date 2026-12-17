import Proofs.Derivation.DerivationMvpolyPolyDefs6
import Proofs.MvPolynomial.MvpolyPolyMatrix237
import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq37
import Proofs.Derivation.DerivationPolyMatrix2

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace aux_sym_4729.M.MvpolyMatrixNs2
open aux_sym_6671 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_4729.K Matrix
variable {R R' N : ℕ} {κ ι α β : Type} [Fintype κ] [Fintype ι] [AuxNs165 ℂ α] [AuxNs165 ℂ β]
theorem complex_lem_202 {a : α} {b : β} (h : aux_sym_9152 ℂ R a b) (l : R ≤ R') : aux_sym_9152 ℂ R' a b :=
  fun j => (h j).imp fun _ p => ⟨⟨p.1.1.trans l, fun m => (p.1.2 m).up l⟩, p.2⟩
theorem aux_sym_816 {f g : α → ℂ} (h : aux_sym_7951 ℂ R fun p : α × ℂ => p.2 * g p.1 - f p.1) (h' : aux_sym_7951 ℂ R fun p : α × ℂ => p.2) (a : α) :
    aux_sym_9152 ℂ R a (f a / g a) := by
  by_cases z : g a = 0
  · exact aux_lem_9572 h' (div_eq_zero_iff.2 (.inr z)) ⟨1, one_ne_zero⟩
  · exact aux_lem_9572 h (sub_eq_zero.2 (div_mul_cancel₀ _ z)) ⟨f a / g a + 1, show (_ + 1) * g a - f a ≠ 0 by
      rwa [add_mul, div_mul_cancel₀ _ z, one_mul, add_sub_cancel_left]⟩
theorem of_complex_lem_15 (b : aux_sym_6058 R) (n : Fintype.card κ ≤ R) (l : N ≤ R) (x : κ → ℂ) (i j : κ) :
    aux_sym_9152 ℂ (A 1 R) x (x i / x j) ∧ ∀ v : ℂ, aux_sym_9152 ℂ (A 1 R) (x, v) (x i ^ N * v / x j ^ N) := by
  have : aux_sym_2733 (aux_sym_4813 b) (Fintype.card κ) 0 := ⟨n⟩
  have : aux_sym_2733 (aux_sym_4813 b) N 0 := ⟨l⟩
  exact ⟨aux_sym_816 (f := fun x : κ → ℂ => x i) (g := fun x : κ → ℂ => x j) (P.mono (aux_sym_68 (aux_sym_4813 b) 30) (aux_le_lem_1210 b 30)) (P.mono (aux_sym_68 (aux_sym_4813 b) 30) (aux_le_lem_1210 b 30)) x,
    fun v => aux_sym_816 (f := fun p : (κ → ℂ) × ℂ => p.1 i ^ N * p.2) (g := fun p : (κ → ℂ) × ℂ => p.1 j ^ N) (P.mono (aux_sym_68 (aux_sym_4813 b) 30) (aux_le_lem_1210 b 30))
      (P.mono (aux_sym_68 (aux_sym_4813 b) 30) (aux_le_lem_1210 b 30)) (x, v)⟩
theorem aux_sym_7313 (b : aux_sym_6058 R) (n : Fintype.card κ ≤ R) (n' : Fintype.card ι ≤ R) (l : N ≤ R) (ε : κ → Fin N → ι)
    {S : (ι → ℂ) × (ι → ℂ) → Prop} (h : aux_sym_7604 R S) :
    aux_sym_7604 (A 1 R) fun w : κ → ℂ => ∃ u : ι → ℂ, ∃ t : ℂ, S (u, u) ∧ t ≠ 0 ∧ ∀ i, w i = t * ∏ j, u (ε i j) := by
  have : aux_sym_2733 (aux_sym_4813 b) (Fintype.card κ) 0 := ⟨n⟩
  have : aux_sym_2733 (aux_sym_4813 b) (Fintype.card ι) 0 := ⟨n'⟩
  have : aux_sym_2733 (aux_sym_4813 b) N 0 := ⟨l⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 b) h).comp
  exact aux_lem_3209 b
theorem aux_sym_226 {F : ℕ → ℕ} (g : AuxStruct114 F) (no : auxDef_4192 F) (de : auxDef_13631 F) (un : complexCardDef F) (aux_sym_638 : complexDef_498 F) {T : aux_sym_6157} (m : T.aux_sym_6412) (h : aux_sym_67 m R) :
    ∃ c : aux_sym_4014, c ≠ 0 ∧ ∀ I, aux_sym_5458 m (F^[5] R) (c • m.J I) := by
  classical
  obtain ⟨ξ, hξ⟩ := (no T m R h).2.1
  have c := g.aux_sym_78 h.1
  obtain ⟨b, h1, -, h2, h3, -⟩ := id h
  have n' := AuxNs4961.ad (j := 0) b h2 (AuxNs4961.aux_sym_2745 (a := 1) b (by decide))
  have n := (AuxNs4961.ad b (AuxNs4961.aux_sym_255 b (AuxNs4961.aux_sym_151 h3) n') (AuxNs4961.aux_sym_2745 (a := 1) b (by decide))).trans g.aux_sym_7235
  replace n' := (AuxNs4961.aux_sym_9569 b (AuxNs4961.aux_sym_151 h1) n').trans g.aux_sym_7235
  choose t ht using fun (I : Fin (T.n + 1) → m.κ) (a : Fin T.n) => (T.aux_sym_1453 _).2 ⟨1, _, _, m.aux_sym_7014 (I a.succ), m.aux_sym_7014 (I 0), rfl⟩
  obtain ⟨e, he⟩ : ∃ e : T.Ω →+* ℂ, ∀ f, e (T.ι f) = T.ev ξ f := ⟨_, IsFractionRing.lift_algebraMap (g := (T.ev ξ).toRingHom) hξ⟩
  have q := of_complex_lem_15 (N := T.k * (T.n + 1)) (le_trans b c.2.1 : aux_sym_6058 (F R)) (h1.trans c.2.1) (by omega) (aux_sym_6799 m ξ)
  have a := g.aux_sym_7235 (R := F R) (j := 1)
  have r : ∀ I a, aux_sym_9152 ℂ (F (F R)) (aux_sym_6799 m ξ) (e (T.φ (t I a))) := fun I _ => by
    rw [ht, map_div₀, he, he]; exact complex_lem_202 (q _ _).1 a
  refine un T m (F (F (F (F R)))) h.up _ m.J ξ _ (by omega) (by rw [Fintype.card_fun, Fintype.card_fin]; omega) hξ
    (fun I => ⟨m.aux_sym_4195 I, AuxNs64.P.aux_lem_23440 I, fun I' => ?_⟩) fun x => (m.aux_sym_8220 x).imp fun I k =>
      right_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne k.1)
  rw [← he, ← he, m.jac I _ (ht I), m.jac I' _ (ht I'), map_mul, map_mul, map_pow, map_pow, he, he, mul_div_mul_comm, div_mul_eq_mul_div,
    ← map_div₀]
  exact aux_sym_638 _ _ _ (show 65536 ≤ _ by omega) (((Fintype.card_prod _ _).trans (mul_one _)).trans_le (by omega)) (show 1 ≤ _ by omega) _ _ _
    (de T m _ h.up ξ e (t I') (t I) hξ he (by rintro ⟨a, u | u⟩; exacts [r I' a u, r I a u]))
    (complex_lem_202 ((q _ _).2 _) (by omega))
theorem aux_lem_22441 {D : AuxStruct54} {M k r : ℕ} {θ : aux_sym_3583 D.n ℝ → Fin r → ℂ} (h : aux_sym_2962.AuxStruct50 M k θ) : AuxStruct23.aux_sym_7418 D M θ k := by
  obtain ⟨⟨𝒯, b, -⟩, aux_sym_5270, f, -, u⟩ := h
  obtain ⟨k', w⟩ := b.full
  refine ⟨aux_sym_5270, fun j g => ⟨u j g, fun ⟨P, p, e⟩ => ⟨((w.2 j g).2 ⟨P, p, e⟩).1, fun γ m y x => ?_⟩⟩⟩
  rw [e _ (aux_sym_122.aux_sym_7798 (aux_sym_298.aux_sym_9507.aux_lem_7335 m) x), e y x, pow_mul, mul_comm]
  exact (congrArg (MvPolynomial.aeval · P) (funext fun i => ((f i).2 γ m y x).trans (mul_comm _ _))).trans (AuxNs6506.aeval_eq_of_mvpoly_lem_43 p _ _)
theorem aux_lem_2764 (D : AuxStruct54) : aux_sym_3340 D D 1 0 := ⟨fun x => by simp, ⟨by ext i j; simp [ad, Matrix.mul_apply],
  le_bot_iff.1 (Submodule.span_le.2 (by
    rintro _ ⟨x, -, y, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 ((show D.aux_decl_364 0 ≤ ⊥ from sInf_le ⟨fun x _ z u => by
      rw [(Submodule.mem_bot ℚ).1 u, Matrix.mulVec_zero]; exact zero_mem _, zero_mem _⟩) h), Matrix.mulVec_zero]
    exact zero_mem _))⟩, fun y u => by rwa [aux_sym_4062, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero]⟩
end aux_sym_4729.M.MvpolyMatrixNs2
namespace aux_sym_6671.aux_sym_67.G
open Matrix Complex MvPolynomial aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_4702
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 aux_sym_3395)
open aux_sym_4729 (aux_sym_2788 AuxNs3439 aux_sym_8270)
open aux_sym_4729.M (AuxStruct101 aux_sym_5458 aux_sym_6799 aux_mem_lem_1024)
open W (aux_sym_5171)
variable {D D' : AuxStruct54} {c : AuxStruct68 D} {Y : aux_sym_10496} {aux_sym_4077 : complexEventuallyNhdsDef_7} {T : aux_sym_6157} (K : (aux_sym_10990 c Y aux_sym_4077).aux_sym_6097 T) {F : ℕ → ℕ}
theorem complex_prod_eq_lem_2 (g : aux_sym_4729.AuxStruct114 F) (sc : ∀ R (m : T.aux_sym_6412), aux_sym_4729.M.aux_sym_67 m R → ∃ c : aux_sym_4702.aux_sym_4014, c ≠ 0 ∧ ∀ I, aux_sym_5458 m (F^[5] R) (c • m.J I))
    (aux_sym_5555 : W.auxDef_5827 K.pt K.g) (J₁ n) {α β j} (h : AuxNs5709 D D' α β) (J : aux_sym_9608 α j) (C : D'.AuxNs171) {M w e R : ℕ} (s1 : aux_sym_2788 D R) (s2 : aux_sym_2788 D' R)
    (lv : aux_sym_4729.AuxNs34 M R) (nm : aux_sym_4729.AuxStruct196 C M (F R)) (aux_sym_7769 : aux_sym_4729.aux_sym_7604 (F R) (aux_sym_4729.complexDef_366 D'.X (C.θ M) fun y => C.θ M (aux_sym_4062 (1 : aux_sym_5046 D'.n ℚ) *ᵥ y + 0)))
    (wt : AuxStruct23.aux_sym_7418 D' M (C.θ M) w) (k : T.k = w * (e + 1)) (kl : T.k ≤ F (F R)) : ∃ m, AuxStruct101 (aux_sym_8270 F R) (aux_sym_2701 K J₁ n) α C M m ∧
      ∃ (ε : m.κ ≃ (Fin (e + 1) → Fin (C.r M))) (s s' : ℂ), ∀ y ∈ D.X, ∀ i,
        T.ev ((aux_sym_2701 K J₁ n).sec y) (m.z i) = (∏ l, C.θ M (aux_sym_79 α y) (ε i l) * (s * (j y)⁻¹ ^ w)) * s' := by
  obtain ⟨p, d, lm⟩ := lv
  obtain ⟨s, θ, s0, hθ, b⟩ := aux_sym_8571 c Y aux_sym_4077 h J C p d wt
  have aux_sym_7933 : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  have aux_sym_1112 := fun m ε s' (f : aux_sym_5171 K.pt K.g (h.AuxNs34 M) θ (C.𝒯 M) (e := e) m ε s') (y : D.X) i =>
    (f.ev.2 y i).trans (congrArg (· * s') (Finset.prod_congr rfl fun l _ => hθ y (ε i l)))
  have v : ∀ m ε s', aux_sym_5171 K.pt K.g (h.AuxNs34 M) θ (C.𝒯 M) (e := e) m ε s' → ∀ (t : ℂˣ) (y : D.X) i, T.ev (K.pt (t, y)) (m.z i) =
      t * ((s * (j y)⁻¹ ^ w) ^ (e + 1) * s') * ∏ l, C.θ M (aux_sym_79 α y) (ε i l) := fun m ε s' f t y i =>
    (congrArg (T.ev · _) ((K.sc t 1 y).trans (by rw [mul_one])).symm).trans ((m.aux_sym_7014 i _ _).trans ((congrArg _ (aux_sym_1112 m ε s' f y i)).trans (by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]; ring)))
  have ch := g.aux_sym_78 s1.1
  have r1 := nm.r
  have e1 : e + 1 ≤ T.k := k ▸ Nat.le_mul_of_pos_left _ wt.1
  have r2 : C.r M ^ (e + 1) ≤ F (F (F R)) := g.pow _
  have aux_sym_1252 := (aux_sym_4729.AuxNs4961.ad (j := 0) (le_trans s1.1 ch.2.1) r1 (aux_sym_4729.AuxNs4961.aux_sym_2745 (a := 1) (le_trans s1.1 ch.2.1) (by decide))).trans g.aux_sym_7235
  have aux_sym_8663 : T.n ≤ R := (K.can.2.trans n).trans_le (le_trans (show Module.finrank ℝ (D.pp D.y₀) / 2 ≤ _ from
    (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))) s1.2.1.1)
  have m0 : ∀ m ε s', aux_sym_5171 K.pt K.g (h.AuxNs34 M) θ (C.𝒯 M) (e := e) m ε s' → aux_sym_4729.M.aux_sym_67 m (F (F (F (F R)))) := fun m ε s' f => by
    have n1 : Fintype.card m.κ = C.r M ^ (e + 1) := (Fintype.card_congr ε).trans (by simp)
    have aux_sym_6544 := f.deg
    have z := fun y => mul_ne_zero (pow_ne_zero (e + 1) (aux_sym_7933 y)) f.ev.1
    rw [Fintype.card_fin] at aux_sym_6544
    refine ⟨show 65536 ≤ _ by omega, by omega, by omega, by omega, by omega, (congrArg (aux_sym_4729.aux_sym_7604 _) (funext fun x => propext ⟨?_, ?_⟩)).mp
      (aux_sym_4729.K.P.aux_lem_13039 (aux_sym_4729.M.MvpolyMatrixNs2.aux_sym_7313 (R := F (F (F R))) (show 65536 ≤ _ by omega) (by omega) ((Fintype.card_fin _).trans_le (by omega))
        (by omega) ε (aux_sym_4729.K.P.aux_lem_13039 aux_sym_7769 (by omega))) g.aux_sym_7235)⟩
    · rintro ⟨u, t, ⟨y, o, r, _, aux_sym_6612, -, q⟩, t0, a⟩
      obtain ⟨y, rfl⟩ := aux_sym_625 h o
      obtain rfl : u = _ := congrArg Prod.fst q
      refine ⟨K.pt (.mk0 _ (div_ne_zero (mul_ne_zero t0 (pow_ne_zero (e + 1) aux_sym_6612)) (z y)), y), funext fun i => (v m ε s' f _ y i).trans ?_⟩
      simp only [a, Units.val_mk0, div_mul_cancel₀ _ (z y), Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_fin]
      exact mul_assoc _ _ _
    rintro ⟨x, rfl⟩
    obtain ⟨⟨t, y⟩, rfl⟩ := K.pt.surjective x
    exact ⟨_, _, ⟨_, h.1.2 _ y.2, 1, 1, one_ne_zero, one_ne_zero, by simp only [L.aux_eq_lem_4667, one_mulVec, add_zero, one_smul]; rfl⟩,
      mul_ne_zero t.ne_zero (z y), v m ε s' f t y⟩
  obtain ⟨m, ε, s', f, aux_sym_9946, E, e2, aux_sym_8362⟩ := aux_sym_5555 _ _ _ _ _ e _ b k fun m ε f => sc _ m (m0 m ε _ f)
  have aux_sym_651 : F^[5] (F (F (F (F R)))) ≤ aux_sym_8270 F R := g.aux_sym_4537 9
  have key : ∀ σ y y' u, σ (C.ζ M) = C.ζ M → (∀ c ∈ E, σ c.1 = c.1) → C.AuxNs1714 σ y y' u → aux_sym_2711 M (u M) 1 → ∃ Φ, T.AuxNs6449 σ Φ ∧
      (∀ i, Φ (m.z i) = m.z i) ∧ ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D'.aux_sym_5807 N, α * (aux_sym_2701 K J₁ n).mat g = aux_sym_3395 γ.1 * α → g ∈ A) →
        ∀ x x' v, C.AuxNs1714 σ (aux_sym_79 α ((aux_sym_2701 K J₁ n).pr x)) (aux_sym_79 α ((aux_sym_2701 K J₁ n).pr x')) v → aux_sym_2711 (M * N) (v (M * N)) (u (M * N)) →
          ∃ s : ℂˣ, T.aux_sym_8306 σ Φ A x (s • x') := fun σ y y' u a a' q r => by
    obtain ⟨Φ, f1, f2, aux_sym_2616⟩ := aux_sym_8362 σ _ _ a' (aux_sym_1274 c Y aux_sym_4077 h J C p d q)
      (fun N => h.le (dvd_mul_right M N)) fun (y y' : D.X) ⟨v, t, t'⟩ => by
        rw [mul_one] at t'
        have := of_complex_lem_674 ((C.ex M σ p d a).2 _ _ v t (aux_sym_2902.aux_lem_30736 t' r)).2.2 ((map_ne_zero σ).2 (aux_sym_7933 y)) (aux_sym_7933 y')
        simp only [← map_mul, ← hθ] at this
        exact this
    refine ⟨Φ, f1, f2, fun N A t l x x' v a b => ?_⟩
    have := aux_sym_2616 N A t (fun γ m => (h.aux_sym_208.1 (h.le (dvd_mul_left N M) m)).elim fun δ k => l _ δ k.1 ((congrArg (α * ·.1.1)
      (K.g.symm_apply_apply γ)).trans k.2)) _ _ (K.pt.symm x).1 (K.pt.symm x').1 ⟨v, a, b⟩
    rwa [Prod.mk.eta, Prod.mk.eta, K.pt.apply_symm_apply, K.pt.apply_symm_apply] at this
  obtain ⟨ζ, aux_sym_7014, aux_sym_619⟩ := aux_sym_7103.P.aux_sym_168 ((E.finite_toSet.image Subtype.val).insert (C.ζ M)) (Set.forall_mem_insert.2
    ⟨(C.base M p d).2, Set.forall_mem_image.2 fun a _ => mem_algebraicClosure_iff.1 a.2⟩)
  exact ⟨m, ⟨⟨aux_sym_4729.M.aux_lem_30134 s1, aux_sym_4729.M.aux_lem_30134 s2, ⟨p, d, by omega⟩, ⟨(m0 m ε _ f).up, fun I => (aux_sym_9946 I).up aux_sym_651⟩, h.aux_decl_212⟩,
    ⟨fun g => ((congrArg (· ∈ m.Γ) (K.g.apply_symm_apply g)).to_iff.symm.trans (f.aux_sym_5807 _)).trans h.aux_sym_208, ⟨e, ε, fun x =>
      ⟨_, fun i => (congrArg (T.ev · _) (K.pt.apply_symm_apply x).symm).trans (v m ε s' f (K.pt.symm x).1 (K.pt.symm x).2 i)⟩,
      fun A _ => A.card_le_univ.trans ((Nat.le_succ _).trans f.deg.ge), f.aux_sym_4076⟩, ζ, (aux_sym_7014.tower_top (A := ℚ)).isAlgebraic,
      fun σ y y' u a => key σ y y' u (aux_sym_7103.P.aux_sym_1011 (aux_sym_619 _ (.inl rfl)) a) fun b t => aux_sym_7103.P.aux_sym_1011 (aux_sym_619 _ (.inr ⟨b, t, rfl⟩)) a⟩,
    fun σ y y' u a => key σ y y' u (a _ (aux_mem_lem_1024 nm.ζ)) fun b t => a _ (aux_mem_lem_1024 (aux_sym_4729.K.P.aux_sym_2284 (algebraMap aux_sym_4702.aux_sym_4014 ℂ) (e2 b t)) aux_sym_651)⟩,
    ε, s, s', fun y q i => (congrArg (fun z => T.ev (K.pt (1, z)) _) (aux_eq_lem_1257 q)).trans (aux_sym_1112 m ε s' f ⟨y, q⟩ i)⟩
theorem aux_lem_24072 (Y : aux_sym_10496) (aux_sym_4077 : complexEventuallyNhdsDef_7) (aux_sym_6746 : auxDef_12483) {S : aux_sym_10109} (g : aux_sym_4729.AuxStruct114 F) (nm : AuxNs3439 F S) (no : aux_sym_4729.M.auxDef_4192 F) (de : aux_sym_4729.M.auxDef_13631 F)
    (un : aux_sym_4729.M.complexCardDef F) (aux_sym_638 : aux_sym_4729.M.complexDef_498 F) : aux_sym_4729.M.auxDef_13342 (aux_sym_8270 F) S ∧ aux_sym_4729.M.AuxNs3205 (aux_sym_8270 F) S := by
  have sc := fun (T : aux_sym_6157) R (m : T.aux_sym_6412) => aux_sym_4729.M.MvpolyMatrixNs2.aux_sym_226 (R := R) g no de un aux_sym_638 m
  have aux_sym_7769 := fun D M R (s : aux_sym_2788 D R) (l : aux_sym_4729.AuxNs34 M R) => nm.aux_sym_8744 D D 1 0 M M R s s l l (fun i j => by
    rw [one_apply]; split_ifs; exacts [Int.cast_one (R := ℚ) ▸ aux_sym_4729.M.aux_lem_15005 s.1 le_rfl, Int.cast_zero (R := ℚ) ▸ aux_sym_4729.M.aux_lem_15005 s.1 zero_le_one])
    (fun _ => show aux_sym_4729.aux_sym_1701 R (0 : ℝ) from Int.cast_zero (R := ℝ) ▸ aux_sym_4729.M.aux_lem_15005 s.1 zero_le_one) (aux_sym_4729.M.MvpolyMatrixNs2.aux_lem_2764 D)
  have aux_sym_2646 : ∀ {D D' : AuxStruct54} {α β}, AuxNs5709 D D' α β → ∃ j, aux_sym_9608 α j ∧ (D = D' → α ≍ (1 : aux_sym_5046 D.n ℚ) → j = 1) := fun h =>
    h.aux_decl_212.elim fun d k => let ⟨j, a, b, c, e, _, f, g⟩ := aux_sym_6746 _ _ d _ k; ⟨j, ⟨a, b, c, f, g⟩, e⟩
  have J₁ : ∀ D : AuxStruct54, aux_sym_9608 (D := D) (D' := D) 1 1 := fun D => (aux_sym_2646 aux_lem_1272).elim fun j k => k.2 rfl .rfl ▸ k.1
  have key : ∀ {D D' : AuxStruct54} {α β j}, AuxNs5709 D D' α β → aux_sym_9608 α j → ∀ (C : D'.AuxNs171) {M w}, 0 < M → 3 ∣ M → AuxStruct23.aux_sym_7418 D' M (C.θ M) w → ∀ e,
      ∃ (c : AuxStruct68 D) (T : aux_sym_6157), c.N = aux_sym_3558 D.L D.y₀ ∧ T.k = w * (e + 1) ∧ ∃ K : (aux_sym_10990 c Y aux_sym_4077).aux_sym_6097 T, W.auxDef_5827 K.pt K.g := fun {D D' α β j} h J C M w p d wt e => by
    obtain ⟨⟨c, -⟩, c', -⟩ := And.intro (Y.aux_sym_1771 D) (Y.aux_sym_1771 D')
    obtain ⟨_, θ, -, -, m⟩ := aux_sym_8571 c Y aux_sym_4077 h J C p d wt
    obtain ⟨T, k⟩ := W.aux_eq_lem_6047 (aux_sym_10990 c Y aux_sym_4077) _ ⟨⟨_, w, _, e, θ, m.toAuxStruct50, rfl⟩, aux_sym_56 c Y aux_sym_4077 h J C⟩
    have := (Y.aux_sym_6849 D D' α ⊤ _ h.aux_sym_369 aux_sym_10665.AuxNs317.aux_sym_9307).2.2.1
    rw [Submodule.map_top, LinearMap.range_eq_top.2 fun x => ⟨β *ᵥ x, (mulVec_mulVec _ _ _).trans (by rw [h.2.2.2, one_mulVec])⟩,
      show D.aux_sym_5355 ⊤ D.y₀ = aux_sym_3558 D.L D.y₀ by rw [AuxStruct54.aux_sym_5355, show aux_sym_4713 (⊤ : aux_sym_5898 D.n) = ⊤ from top_unique fun _ _ => L.aux_lem_29828, top_inf_eq]; rfl] at this
    exact ⟨c, T, (Nat.succ.inj (J.wr c c').1).symm.trans ((Y.wz D' M _ _ _ p d (C.base M p d).1 c' _ (h.1.2 _ aux_sym_4150)).1.trans this), k⟩
  refine ⟨fun D R l D' α M aux_sym_7933 lR s h => ?_, fun D M R s l => ?_⟩
  · choose β v using fun i => (h i).1.elim fun _ ⟨_, a, β, b, e, e', _⟩ => (⟨β, a, b, e, e'⟩ : ∃ β, AuxNs5709 D (D' i) (α i) β)
    choose j J _ using fun i => aux_sym_2646 (v i)
    have N := fun i => nm.nm _ _ R (h i).2.1 (h i).2.2
    choose w wl wt using fun i => (N i).bs
    replace wt := fun i => aux_sym_4729.M.MvpolyMatrixNs2.aux_lem_22441 (wt i)
    choose e he using fun i => Nat.exists_eq_succ_of_ne_zero (Finset.prod_pos (s := Finset.univ.erase i) fun i _ => (wt i).1).ne'
    replace he : ∀ i, ∏ i, w i = w i * (e i + 1) := fun i => (Finset.mul_prod_erase _ w (Finset.mem_univ i)).symm.trans (congrArg _ (he i))
    obtain ⟨c, T, n, k, K, aux_sym_5555⟩ := key (v ⟨0, aux_sym_7933⟩) (J _) _ (h _).2.2.1 (h _).2.2.2.1 (wt _) (e ⟨0, aux_sym_7933⟩)
    have ch := g.aux_sym_78 s.1
    exact ⟨T, aux_sym_2701 K (J₁ D) n, fun i => (complex_prod_eq_lem_2 K g (sc T) aux_sym_5555 _ n (v i) (J i) _ s (h i).2.1 (h i).2.2 (N i) (aux_sym_7769 _ _ _ (h i).2.1 (h i).2.2)
      (wt i) (k.trans ((he _).symm.trans (he i))) ((k.trans (he _).symm).trans_le ((Finset.prod_le_pow_card _ _ _ fun i _ => wl i).trans
        (g.pow _ le_rfl ((Finset.card_fin l).trans_le (by omega)))))).imp fun _ => And.left⟩
  obtain ⟨w, wl, wt⟩ := (nm.nm D M R s l).bs
  replace wt := aux_sym_4729.M.MvpolyMatrixNs2.aux_lem_22441 wt
  obtain ⟨c, T, n, k, K, aux_sym_5555⟩ := key aux_lem_1272 (J₁ D) _ l.1 l.2.1 wt 0
  obtain ⟨m, a, ε, t, t', b⟩ := complex_prod_eq_lem_2 K g (sc T) aux_sym_5555 (J₁ D) n aux_lem_1272 (J₁ D) _ s s l (nm.nm D M R s l) (aux_sym_7769 D M R s l) wt k
    ((k.trans (mul_one w)).trans_le (wl.trans (g.aux_sym_3 _)))
  exact ⟨T, _, m, ⟨a, rfl⟩, (k.trans (mul_one w)).symm ▸ wt, ε.trans (Equiv.funUnique (Fin 1) _), t * t', fun y q i => (b y q i).trans
    ((congrArg (· * t') (by simp [aux_lem_7875, mul_comm])).trans (mul_right_comm t _ t'))⟩
end aux_sym_6671.aux_sym_67.G
