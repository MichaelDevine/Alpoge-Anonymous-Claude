import Proofs.Complex.ComplexLe4
import Proofs.MvPolynomial.MvpolyRingHomSubfield3
import Proofs.MvPolynomial.MvpolyMatrixRingHomMem5

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.P
open aux_sym_9078 aux_sym_2832 MvPolynomial AuxNs893 AuxNs893.P AuxNs1671 AuxNs1671.AuxNs576
open aux_sym_3620 (aux_sym_6058 E Le)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 ht aux_sym_638 auxDef_6)
open aux_sym_4729 (AuxStruct114 aux_sym_8270 aux_sym_17 aux_sym_1701)
attribute [local irreducible] aux_sym_3620.E
variable {R : ℕ}

structure AuxNs2746 (R : ℕ) where
  (S S' : AuxNs576)
  aux_sym_3505 : S.AuxNs297 S'
  p : S.A
  q : S'.A
  (m m' : ℕ)
  𝒢 : Set (MvPolynomial (Fin m ⊕ S.κ) ℤ)
  a : Fin m' → ℂ
  e₁ : Fin m → Fin m'
  e₃ : Fin m'
  i : S.κ
  i' : S'.κ
  G : AuxStruct184
  k : aux_sym_6675
  pos : 1 ≤ R
  pr : aux_sym_7730 aux_sym_3505 (a e₃) R
  h𝒢 : AuxNs2430 R 𝒢
  aux_sym_9366 : aux_sym_3505.R p q
  full : S'.sd q + aux_sym_3505.lam ≤ S.sd p
  alg : ∀ i, a i ∈ F.aux_sym_4014
  mem : p ∈ AuxNs473 S.X S.θ 𝒢 (a ∘ e₁)
  aux_sym_9867 : ¬ F.AuxNs156 S.X S.θ S.sp (AuxNs473 S.X S.θ 𝒢 (a ∘ e₁)) p
  ne : S.θ p i ≠ 0 ∧ S'.θ q i' ≠ 0

namespace AuxNs2746
variable (s : AuxNs2746 R)
def y : s.S.κ → ℂ := F.aux_sym_138 s.S.θ s.i s.p
def y' : s.S'.κ → ℂ := F.aux_sym_138 s.S'.θ s.i' s.q

theorem aux_sym_216 {T T'} (h : s.aux_sym_3505.R T T') (v : T ∈ AuxNs473 s.S.X s.S.θ s.𝒢 (s.a ∘ s.e₁)) (lo : s.p ∈ s.S.aux_decl_322 F.aux_sym_4014 T)
    (sd : s.S'.sd T' ≤ s.S'.sd s.q + s.S'.aux_sym_7125 T') : s.S.aux_sym_7125 T = 0 ∧ s.S'.aux_sym_7125 T' = 0 := by
  obtain ⟨a1, a2, a3, aux_sym_6438, -⟩ := s.aux_sym_3505.mem _ _ h
  have r1 : s.S'.aux_sym_7125 T' ≤ s.S.aux_sym_7125 T := aux_le_lem_6591 s.k.hRK (s.S.model.ne _ a1) (s.S'.model.ne _ a2) a3
  have e : s.S.aux_sym_3558 (s.S.aux_decl_322 F.aux_sym_4014 T) = s.S.aux_sym_7125 T := aux_eq_lem_6353 s.G s.k a1
  suffices z : s.S.aux_sym_7125 T = 0 from ⟨z, by omega⟩
  by_contra z
  refine s.aux_sym_9867 ⟨_, aux_lem_22222 s.G a1, lo, aux_lem_18486 ((of_mvpoly_subfield_lem_4 _ s.S.θ s.h𝒢 le_rfl (a := s.a ∘ s.e₁) fun i => s.alg _).aux_decl_184 subset_rfl) v,
    e.ge.trans' (Nat.one_le_iff_ne_zero.2 z), fun τ hτ => (aux_le_lem_2991 s.G s.k a1 hτ).1.trans ?_⟩
  have := s.full
  show _ ≤ s.S.sd s.p + s.S.aux_sym_3558 (s.S.aux_decl_322 F.aux_sym_4014 T)
  omega

theorem gen {σ : Type} [Fintype σ] {S : σ → ℂ} {I : Ideal (MvPolynomial σ ℂ)} (hI : auxDef_9977 R S I) (ia : Fin s.m' → σ) (h_step_42991 : s.S.κ → σ)
    (h_step_20733 : s.S'.κ → σ) (ha : S ∘ ia = s.a) (hy : S ∘ h_step_42991 = s.y) (hy' : S ∘ h_step_20733 = s.y') (aux_sym_2745 : ∀ i, X (ia i) - C (s.a i) ∈ I) :
    ∃ (ξ : σ → ℂ) (T : _) (T' : _), (∀ P ∈ I, eval ξ P = 0) ∧ (∀ P, Over F.aux_sym_4014 P → eval ξ P = 0 → P ∈ I) ∧ s.aux_sym_3505.R T T' ∧
      T ∈ AuxNs473 s.S.X s.S.θ s.𝒢 (s.a ∘ s.e₁) ∧ s.p ∈ s.S.aux_decl_322 F.aux_sym_4014 T ∧ aux_sym_5591 (s.S.θ T) (ξ ∘ h_step_42991) ∧ aux_sym_5591 (s.S'.θ T') (ξ ∘ h_step_20733) ∧
      ξ (h_step_42991 s.i) = 1 ∧ ξ (h_step_20733 s.i') = 1 := by
  obtain ⟨ξ, z, aux_sym_10007⟩ := s.G.f.fld_1575 σ I F.aux_sym_4014 hI.1 complex_lem_71
  replace z : ∀ P ∈ I, eval ξ P = 0 := fun P h => (mem_zeroLocus_iff.1 z P h :)
  have rel : ∀ f : MvPolynomial σ ℤ, aux_sym_3096.aux_sym_4958 f R (2 ^ R) → aeval S f = 0 → aeval ξ f = 0 := fun f a b =>
    (eval_eq_lem_112 ξ f).symm.trans (z _ (hI.2.2 f a b))
  have ne : ∀ i, S i ≠ 0 → ξ i ≠ 0 := fun i h k =>
    h ((eval_X i).symm.trans (hI.2.1 _ (aux_sym_10007 _ (mvpoly_complex_of_subfield_lem_2 _ i) ((eval_X i).trans k))))
  have aux_sym_10896 : ξ ∘ ia = s.a := funext fun i => by simpa [sub_eq_zero] using z _ (aux_sym_2745 i)
  have aux_sym_9620 : aux_sym_5591 (s.S.θ s.p) (S ∘ h_step_42991) := by rw [hy]; exact aux_lem_28525 s.ne.1
  have ev : ∀ (t : σ → ℂ) (f : MvPolynomial (Unit ⊕ s.S.κ ⊕ s.S'.κ) ℤ), aeval t (rename (Sum.elim (fun _ => ia s.e₃) (Sum.elim h_step_42991 h_step_20733)) f) =
      aeval (Sum.elim (fun _ => (t ∘ ia) s.e₃) (Sum.elim (t ∘ h_step_42991) (t ∘ h_step_20733))) f := fun t f => by
    rw [aeval_rename, Sum.comp_elim, Sum.comp_elim]; rfl
  obtain ⟨T, T', r, aux_sym_1323, aux_sym_1492⟩ := s.pr _ _ (S ∘ h_step_42991) (S ∘ h_step_20733) (ξ ∘ h_step_42991) (ξ ∘ h_step_20733) s.aux_sym_9366 aux_sym_9620 (by rw [hy']; exact aux_lem_28525 s.ne.2)
    (fun f a b => by rw [← aux_sym_10896, ← ev]; exact rel _ (aux_lem_27216 a _) (by rwa [ev, ha])) (fun _ => ne _) fun _ => ne _
  have one : ∀ j, S j = 1 → 1 ≤ R → ξ j = 1 := fun j e l => by
    simpa [sub_eq_zero] using rel (X j - monomial 0 1) (((aux_sym_3096.aux_sym_4958.X j).aux_sym_60 ((aux_lem_8133 0).mono (by simp) le_rfl)).mono l (by
      have := le_self_pow₀ (one_le_two (α := ℝ)) (show R ≠ 0 by omega)
      linarith)) (by simp [e])
  refine ⟨ξ, T, T', z, aux_sym_10007, r, ⟨(s.aux_sym_3505.mem _ _ r).1, fun P hP => ?_⟩, ⟨s.mem.1, ?_⟩, aux_sym_1323, aux_sym_1492,
    one _ ((congrFun hy _).trans (div_self s.ne.1)) s.pos, one _ ((congrFun hy' _).trans (div_self s.ne.2)) s.pos⟩
  · obtain ⟨aux_sym_6886, k, hk⟩ := s.h𝒢 P hP
    have ev : ∀ t : σ → ℂ, aeval t (rename (Sum.elim (ia ∘ s.e₁) h_step_42991) P) =
        aeval (Sum.elim ((t ∘ ia) ∘ s.e₁) (t ∘ h_step_42991)) P := fun t => by
      rw [aeval_rename, Sum.comp_elim]
      rfl
    rw [← aeval_iff_of_mvpoly_complex_lem_2 _ hk aux_sym_1323, ← aux_sym_10896, ← ev]
    refine rel _ (aux_lem_27216 aux_sym_6886 _) ?_
    rw [ev, ha, aeval_iff_of_mvpoly_complex_lem_2 _ hk aux_sym_9620]
    exact s.mem.2 P hP
  · rintro _ ⟨k, P, hk, o, rfl⟩ h
    have := hI.2.1 _ (aux_sym_10007 _ (aux_lem_13773 o h_step_42991) (by rw [eval_rename, eval_iff_of_mvpoly_complex_lem_3 hk aux_sym_1323]; exact h))
    rwa [eval_rename, eval_iff_of_mvpoly_complex_lem_3 hk aux_sym_9620] at this

theorem aux_sym_5581 {κ : Type} {x y : κ → ℂ} (h : aux_sym_5591 x y) {i : κ} (e : y i = 1) (k : ∀ c j, x j / x c ∈ F.aux_sym_4014) (j : κ) : y j ∈ F.aux_sym_4014 := by
  have := congrFun (eq_of_complex_lem_200 h) (j, i)
  rw [← div_one (y j), ← e]
  exact this.symm.subst (motive := (· ∈ F.aux_sym_4014)) (k i j)

theorem aux_mem_lem_530 {I} (hI : auxDef_9977 R (Sum.elim (Sum.elim s.a s.y') s.y) I) (aux_sym_2745 : ∀ i, X (.inl i) - C (Sum.elim s.a s.y' i) ∈ I) (j : s.S.κ) :
    X (.inr j) - C (s.y j) ∈ I := by
  obtain ⟨ξ, T, T', z, aux_sym_10007, a1, aux_sym_6438, aux_sym_6135, aux_sym_1912, aux_sym_10581, o, -⟩ := s.gen hI (fun i => .inl (.inl i)) .inr (fun i => .inl (.inr i))
    rfl rfl rfl fun i => aux_sym_2745 (.inl i)
  obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := s.aux_sym_3505.mem _ _ a1
  rw [show (ξ ∘ fun i => .inl (.inr i)) = s.y' from funext fun i => by simpa [sub_eq_zero] using z _ (aux_sym_2745 (.inr i))] at aux_sym_10581
  have k := (s.aux_sym_216 a1 aux_sym_6438 aux_sym_6135 (le_add_right (aux_le_lem_2991 s.G s.k (s.aux_sym_3505.mem _ _ s.aux_sym_9366).2.1 ⟨aux_sym_6691, by
    rintro _ ⟨k, P, hk, -, rfl⟩ h
    exact (eval_iff_of_mvpoly_complex_lem_3 hk aux_sym_10581).1 ((eval_iff_of_mvpoly_complex_lem_3 hk (aux_lem_28525 s.ne.2)).2 h)⟩).1)).1
  exact AuxNs893.P.AuxNs2746.aux_sym_6069 hI aux_sym_10007 (j := .inr j) (aux_sym_5581 aux_sym_1912 o ((iff_of_subfield_complex_lem_3 s.k.hRK (s.S.model.ne _ aux_sym_8407)).1 k) j)

theorem aux_mem_lem_109 (aux_sym_7712 : ∀ j, s.y j ∈ F.aux_sym_4014) {I} (hI : auxDef_9977 R (Sum.elim (Sum.elim s.a s.y) s.y') I)
    (aux_sym_2745 : ∀ i, X (.inl i) - C (Sum.elim s.a s.y i) ∈ I) (j : s.S'.κ) : X (.inr j) - C (s.y' j) ∈ I := by
  obtain ⟨ξ, T, T', z, aux_sym_10007, a1, -, -, aux_sym_1912, aux_sym_10581, -, o⟩ := s.gen hI (fun i => .inl (.inl i)) (fun i => .inl (.inr i)) .inr
    rfl rfl rfl fun i => aux_sym_2745 (.inl i)
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, -⟩ := s.aux_sym_3505.mem _ _ a1
  rw [show (ξ ∘ fun i => .inl (.inr i)) = s.y from funext fun i => by simpa [sub_eq_zero] using z _ (aux_sym_2745 (.inr i))] at aux_sym_1912
  have k := aux_le_lem_6591 s.k.hRK (s.S.model.ne _ aux_sym_8407) (s.S'.model.ne _ aux_sym_6691) aux_sym_5404
  rw [(iff_of_subfield_complex_lem_3 s.k.hRK (s.S.model.ne _ aux_sym_8407)).2 fun c i => (congrFun (eq_of_complex_lem_200 aux_sym_1912) (i, c)).subst
    (motive := (· ∈ F.aux_sym_4014)) (div_mem (aux_sym_7712 i) (aux_sym_7712 c)), Nat.le_zero, iff_of_subfield_complex_lem_3 s.k.hRK (s.S'.model.ne _ aux_sym_6691)] at k
  exact AuxNs893.P.AuxNs2746.aux_sym_6069 hI aux_sym_10007 (j := .inr j) (aux_sym_5581 aux_sym_10581 o k j)

def aux_sym_359 (R' : ℕ) : Set (MvPolynomial (Fin s.m' ⊕ s.S'.κ) ℤ) := {P | (aux_sym_3096.aux_sym_4958 P R' (2 ^ R') ∧
  ∃ k : ℕ, P.IsWeightedHomogeneous (wt _ _) k) ∧ aeval (Sum.elim s.a (s.S'.θ s.q)) P = 0}

theorem lift (aux_sym_1573 : AuxNs4987) (hR : aux_sym_6058 R) (c1 : Fintype.card (Fin s.m' ⊕ s.S'.κ) ≤ R) (c2 : Fintype.card s.S.κ ≤ R) :
    ¬ F.AuxNs156 s.S'.X s.S'.θ s.S'.sp (AuxNs473 s.S'.X s.S'.θ (s.aux_sym_359 (E 3 R)) s.a) s.q := by
  rintro ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648, h_step_39768⟩
  obtain ⟨pr, hz, -⟩ := ((s.G.f.fld_710 _ _ _ s.S'.θ s.S'.𝒯 s.S'.model).2 s.i').1 W aux_sym_3055 ⟨_, aux_sym_2416, s.ne.2⟩
  have aux_sym_9440 : ∀ P, P ∈ F.aux_sym_3151 s.S'.θ s.i' W ↔ ∀ τ ∈ W, s.S'.θ τ s.i' ≠ 0 → eval (F.aux_sym_138 s.S'.θ s.i' τ) P = 0 := fun P =>
    ⟨fun h τ a b => (mem_vanishingIdeal_iff.1 h _ ⟨τ, ⟨a, b⟩, rfl⟩ :),
      fun h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, ⟨a, b⟩, rfl⟩; exact h τ a b)⟩
  obtain ⟨I, hI, aux_sym_9054⟩ := aux_sym_1573 _ _ R hR c1 c2 (Sum.elim s.a s.y') s.y
    ((F.aux_sym_3151 s.S'.θ s.i' W).comap (aux_sym_8367 s.a)) ⟨Ideal.comap_isPrime _ _, fun P h =>
      (eval_eq_of_mvpoly_complex_lem_24 _ _ P).symm.trans ((aux_sym_9440 _).1 (Ideal.mem_comap.1 h) _ aux_sym_2416 s.ne.2),
      fun f a b => Ideal.mem_comap.2 <| (aux_sym_9440 _).2 fun τ t1 t2 => by
        obtain ⟨P, p1, p2, aux_sym_838⟩ := mvpoly_complex_eq_lem_13 aux_sym_3096.aux_sym_2249.aux_decl_287 a s.i'
        have aux_sym_6150 : Le 0 (E 2 R) (E 2 R) := Le.aux_decl_256 le_rfl
        rw [eval_eq_of_mvpoly_complex_lem_24, eval_eq_lem_112, ← aux_sym_838 _ _ (div_self t2), aeval_iff_of_mvpoly_complex_lem_2 _ p2 (aux_lem_28525 t2)]
        refine (aux_sym_9490 t1).2 P ⟨⟨p1.mono (aux_sym_3620.aux_sym_302 hR (aux_sym_6150.add aux_sym_6150).mono) ?_, _, p2⟩, ?_⟩
        · refine (Nat.cast_le.2 (le_trans (aux_sym_3620.aux_sym_302 (k := 2) hR (Le.mono (j := 5) ?_))
            Nat.lt_two_pow_self.le)).trans_eq (by push_cast; rfl)
          exact Le.mul (Le.add (Le.aux_decl_256 le_rfl) Le.aux_sym_373) (Le.mul (Le.pow (aux_sym_6150.add Le.aux_sym_373) (Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 2 c1)))
            (Le.pow Le.aux_sym_373 (Le.aux_decl_256 le_rfl)))
        · rw [← aeval_iff_of_mvpoly_complex_lem_2 _ p2 (aux_lem_28525 s.ne.2), aux_sym_838 _ _ (div_self s.ne.2)]
          exact b⟩
  obtain ⟨ξ, T, T', z, aux_sym_10007, a1, aux_sym_6438, aux_sym_6135, -, aux_sym_10581, -⟩ := s.gen hI (fun i => .inl (.inl i)) .inr (fun i => .inl (.inr i))
    rfl rfl rfl fun i => by
      have := (aux_sym_9054 (X (.inl i) - C (s.a i))).2 (by simp [Ideal.mem_comap, aux_sym_8367])
      rwa [map_sub, rename_X, rename_C] at this
  have a2 := (s.aux_sym_3505.mem _ _ a1).2.1
  have up : ∀ Q, rename (fun i => Sum.inl (Sum.inr i)) Q ∈ I ↔ Q ∈ F.aux_sym_3151 s.S'.θ s.i' W := fun Q => by
    have := aux_sym_9054 (rename Sum.inr Q)
    rw [rename_rename, Ideal.mem_comap, aux_sym_8367, bind₁_rename, Sum.elim_comp_inr, bind₁_X_left] at this
    exact this
  have m1 : T' ∈ W := hz.subset ⟨a2, fun Q hQ k hk => (eval_iff_of_mvpoly_complex_lem_3 hk aux_sym_10581).1 (by rw [← eval_rename]; exact z _ ((up Q).2 hQ))⟩
  have aux_sym_1112 : s.S'.aux_sym_3558 W ≤ s.S'.aux_sym_7125 T' := (mono (W' := s.S'.aux_decl_322 F.aux_sym_4014 T') s.G fun τ t => ⟨(hz.superset t).1, by
    rintro _ ⟨k, Q, hk, o, rfl⟩ h
    exact (hz.superset t).2 Q ((up Q).1 (aux_sym_10007 _ (aux_lem_13773 o _) (by
      rw [eval_rename]; exact (eval_iff_of_mvpoly_complex_lem_3 hk aux_sym_10581).2 h))) k hk⟩).trans (aux_eq_lem_6353 (K := F.aux_sym_4014) s.G s.k a2).le
  have := (s.aux_sym_216 a1 aux_sym_6438 aux_sym_6135 ((h_step_39768 T' m1).trans (Nat.add_le_add_left aux_sym_1112 _))).2
  exact absurd (aux_sym_4648.trans aux_sym_1112) (by omega)
end AuxNs2746

theorem aux_decl_138 (G : AuxStruct184) (S : AuxNs576) {μ : ℕ} {𝒢 : Set (MvPolynomial (Fin μ ⊕ S.κ) ℤ)} (h : AuxNs2430 R 𝒢) {a : Fin μ → ℂ} {σ : ℂ ≃+* ℂ}
    (s1 : ∀ i, σ (a i) = a i) (s2 : σ S.ζ = S.ζ) {p p'} (c : F.AuxNs39 S.X S.θ σ p p') (m : p ∈ AuxNs473 S.X S.θ 𝒢 a)
    (aux_sym_9867 : ¬ F.AuxNs156 S.X S.θ S.sp (AuxNs473 S.X S.θ 𝒢 a) p) : S.sd p' = S.sd p ∧ p' ∈ AuxNs473 S.X S.θ 𝒢 a ∧
      ¬ F.AuxNs156 S.X S.θ S.sp (AuxNs473 S.X S.θ 𝒢 a) p' ∧ aux_sym_638 (S.θ p') = fun i => σ (aux_sym_638 (S.θ p) i) := by
  obtain ⟨aux_sym_7167, aux_sym_4350⟩ := ((G.f.fld_2746 _ _ _ S.θ S.𝒯 _ _ _ _ S.model S.spec).2.2 σ s2).2 p p' c
  obtain ⟨aux_sym_725, aux_sym_5151⟩ := (aux_sym_4350 ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
    ((of_mvpoly_subfield_lem_4 _ _ h le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) s1).aux_decl_184 subset_rfl)
  exact ⟨aux_sym_7167, aux_sym_725.1 m, fun k => aux_sym_9867 (aux_sym_5151 k), (eq_of_complex_lem_200 c.2.2).trans (funext fun i => (map_div₀ σ _ _).symm)⟩

theorem aux_sym_283 (G₀ : AuxStruct184) (k₀ : aux_sym_6675) (h0 : auxDef_6) (aux_sym_1573 : AuxNs4987) (iso : auxDef_388) (aux_sym_9687 : ringHomComplexCardDef) : AuxNs189 := by
  rintro Φ S R g aux_sym_7269 cn ⟨J, S', aux_sym_3505, G, n, z, st, aux_sym_5952⟩ μ hμ 𝒢 h𝒢 a d t t' p hp ar h_step_21207 aux_sym_9867
  obtain ⟨-, ha, t0⟩ := aux_le_lem_3008 h0 ar
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have aux_sym_5471 : (2 : ℝ) ≤ d + t + 2 := by linarith
  have cl : ∀ s j b p p', R < n j + s → z j ≤ b → R ≤ b → G j p p' → p ∈ AuxNs473 S.X S.θ 𝒢 a → aux_sym_235 (Sum.elim a (aux_sym_638 (S.θ p))) d →
      ¬ F.AuxNs156 S.X S.θ S.sp (AuxNs473 S.X S.θ 𝒢 a) p → aux_sym_5258 (aux_sym_638 (S.θ p)) ((d + t + 2) ^ Φ^[s * 7] b) := fun s => by
    induction s with
    | zero => exact fun j _ _ _ h => absurd (aux_sym_5952 j).1 (not_le.2 h)
    | succ s ih =>
    intro j b₀ p q lt aux_sym_10669 h_step_27860 gj hp dg aux_sym_9867
    obtain ⟨-, h_step_23346, aux_sym_1009, aux_sym_4329, g1, g2, aux_sym_8244⟩ := aux_sym_5952 j
    have aux_sym_3389 : aux_sym_6058 b₀ := le_trans aux_sym_7269 h_step_27860
    obtain ⟨ρ, r1, r2, aux_sym_1252⟩ := aux_sym_9687 b₀ aux_sym_3389
    obtain ⟨b, hb⟩ : ∃ b, b = aux_sym_4729.A 20 b₀ := ⟨_, rfl⟩
    have lb : b₀ ≤ b := (aux_le_lem_6523 (m := 0) (by norm_num) b₀).trans hb.ge
    have ub : b ≤ Φ^[3] b₀ := (hb.le.trans (aux_le_lem_6523 (by norm_num) b₀)).trans (aux_le_lem_3118 g 3 b₀)
    replace aux_sym_1252 := aux_sym_1252 S _ (aux_sym_3505 j) (cn.1.trans h_step_27860) (h_step_23346.1.trans aux_sym_10669) fun w x w' x' e => aux_sym_1009 w x w' x' fun P Q u v =>
      e P Q ⟨u.1.trans aux_sym_10669, fun m => aux_lem_27089 (u.2 m) aux_sym_10669⟩ ⟨v.1.trans aux_sym_10669, fun m => aux_lem_27089 (v.2 m) aux_sym_10669⟩
    rw [← hb] at r1 aux_sym_1252
    have aux_sym_1749 := aux_sym_3389.mono lb
    obtain ⟨U, hU⟩ : ∃ U, U = Φ^[5] b₀ := ⟨_, rfl⟩
    have aux_sym_5034 : ∀ {x}, x ≤ E 6 b → x ≤ U := fun h => (h.trans ((aux_le_lem_461 g aux_sym_1749 ub).trans (aux_le_lem_8743 g (by norm_num) _))).trans_eq hU.symm
    have h_step_24890 : Φ (E 3 (E 1 b)) ≤ U := (aux_le_lem_9924 g ((aux_sym_3620.aux_eq_lem_9873 3 1 b).le.trans (aux_le_lem_461 g aux_sym_1749 ub))).trans_eq hU.symm
    have h_step_5063 : b ≤ U := aux_sym_5034 (aux_sym_3620.aux_le_lem_6896 _ _)
    have h_step_26271 : (b : ℝ) ≤ U := Nat.cast_le.2 h_step_5063
    have h_step_22266 := aux_sym_1749.mono h_step_5063
    have aux_sym_8753 : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) h_step_22266
    obtain ⟨h_step_16186, aux_sym_5470, -⟩ := aux_le_lem_3008 h0 r1
    obtain ⟨aux_sym_9366, full⟩ := g1 _ _ gj
    have aux_sym_4611 := ((aux_sym_3505 j).mem _ _ aux_sym_9366).2.1
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (S.model.ne _ hp.1)
    obtain ⟨i', hi'⟩ := Function.ne_iff.1 ((S' j).model.ne _ aux_sym_4611)
    have aux_sym_6150 : Le 0 b b := Le.aux_decl_256 le_rfl
    have aux_sym_9087 : 4 * b ≤ E 1 b := aux_sym_3620.aux_sym_10407 aux_sym_1749 (Le.mul Le.aux_sym_373 aux_sym_6150).mono
    have h_step_21350 : 65536 ≤ b := aux_sym_1749
    have n0 := cn.1
    have h_step_50395 := h_step_23346.1
    have aux_sym_5928 : ∀ P : ℂ → Prop, (∀ i, P (a i)) → P ρ → ∀ i, P ((Fin.cons ρ a : Fin (μ + 1) → ℂ) i) := fun P h1 h2 i => Fin.cases h2 h1 i
    let T : AuxNs2746 (E 1 b) :=
      { S := S, S' := S' j, aux_sym_3505 := aux_sym_3505 j, p := p, q := q, m := μ, m' := μ + 1, 𝒢 := 𝒢, a := Fin.cons ρ a, e₁ := Fin.succ, e₃ := 0, i := i, i' := i'
        G := G₀, k := k₀, pos := by omega
        pr := fun p p' u u' x x' v1 v2 v3 aux_sym_5719 => aux_sym_1252 p p' u u' x x' v1 v2 v3 fun f w => aux_sym_5719 f (of_mvpoly_lem_48 w (by omega) (by omega))
        h𝒢 := fun P h => ⟨of_mvpoly_lem_48 (h𝒢 P h).1 (by omega) (by omega), (h𝒢 P h).2⟩
        aux_sym_9366 := aux_sym_9366, full := full, alg := aux_sym_5928 (· ∈ F.aux_sym_4014) (fun j => dg.aux_sym_299 (.inl j)) (h_step_16186.aux_sym_299 ()), mem := hp, aux_sym_9867 := aux_sym_9867, ne := ⟨hi, hi'⟩ }
    have h_step_33566 := aux_sym_1749.E 1
    have c1 : Fintype.card (Fin (μ + 1) ⊕ S.κ) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin]; omega
    have c2 : Fintype.card (Fin (μ + 1) ⊕ (S' j).κ) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin]; omega
    have aux_sym_10146 : Fintype.card S.κ ≤ E 1 b := by omega
    have aux_sym_10046 : Fintype.card (S' j).κ ≤ E 1 b := by omega
    have D1 : aux_sym_235 (Sum.elim T.a T.y) (d * b) := (dg.elim h_step_16186).aux_decl_157 le_rfl fun k h => by
      rintro (j | j)
      exacts [aux_sym_5928 (· ∈ k) (fun j => h (.inl (.inl j))) (h (.inr ())) j, h (.inl (.inr (j, i)))]
    have aux_sym_6595 : E 4 (E 1 b) = E 5 b := aux_sym_3620.aux_eq_lem_9873 4 1 b
    have D2 : aux_sym_235 (Sum.elim T.a T.y') (U * d) := (aux_le_lem_3008 h0 (iso _ _ _ _ h_step_33566 c1 aux_sym_10046 aux_sym_10046 (Sum.elim T.a T.y) T.y' id _ _ (sum_lem_103 h0 D1)
      fun I hI aux_sym_2745 j => T.aux_mem_lem_109 (fun j => D1.aux_sym_299 (.inr j)) hI aux_sym_2745 j)).1.aux_decl_157 (by
        have : E 5 b * b ≤ U := aux_sym_5034 (aux_sym_3620.aux_sym_302 aux_sym_1749 (Le.mono (j := 1) (Le.mul (Le.aux_decl_256 le_rfl) (Le.aux_decl_256 (aux_sym_3620.aux_le_lem_6896 5 b)))))
        rw [aux_sym_6595]
        exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right d this)) fun k h => by
      rintro (j | j)
      exacts [h (.inl (.inl j)), h (.inr j)]
    have H1 : aux_sym_5258 T.a (t + b) := aux_sym_5928 (aux_sym_260 · ≤ t + b) (fun j => (ha j).trans (by linarith [Nat.cast_nonneg (α := ℝ) b]))
      ((aux_sym_5470 ()).trans (by linarith))
    have aux_sym_753 : aux_sym_235 (Sum.elim T.a (aux_sym_638 ((S' j).θ q))) (U * d) := D2.aux_decl_157 le_rfl fun k h => by
      rintro (j | j)
      · exact h (.inl j)
      · exact (congrFun (eq_of_complex_lem_200 (aux_lem_28525 hi')) j).subst (motive := (· ∈ k)) (div_mem (h (.inr j.1)) (h (.inr j.2)))
    have h_step_6189 : z j ≤ E 3 (E 1 b) := aux_sym_3620.aux_sym_8093 3 (by omega)
    have aux_sym_9084 : ((E 1 b * b + 2 : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (aux_sym_5034 (aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 1) aux_sym_1749
      (Le.mono (j := 2) (Le.add (Le.mul (Le.aux_decl_256 le_rfl) (Le.aux_decl_256 (aux_sym_3620.aux_le_lem_6896 1 b))) Le.aux_sym_373)))))
    have aux_sym_1384 : ((E 1 b : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (aux_sym_5034 (aux_sym_3620.up le_rfl))
    rw [add_mul, one_mul, Function.iterate_add_apply]
    rcases aux_sym_4329 _ h_step_6189 (μ + 1) (aux_sym_3620.aux_sym_8093 3 (by omega)) (T.aux_sym_359 _) (fun _ h => h.1) T.a (U * d) (E 1 b * (t + b)) _ q ⟨aux_sym_4611, fun _ h => h.2⟩
      (aux_lem_26564 h0 (D2.aux_decl_157 le_rfl fun k h i => h (.inl i)) H1 (by positivity) (by rw [Fintype.card_fin]; show μ + 1 ≤ _; omega)) (sum_lem_103 h0 aux_sym_753)
      (T.lift aux_sym_1573 h_step_33566 c2 aux_sym_10146) with h | ⟨σ, q₁, s1, aux_sym_4629, id⟩
    · have H2 := (aux_le_lem_3008 h0 h).2.1
      have w : (((U * d : ℕ) : ℝ) + E 1 b * (t + b) + 2) ^ Φ (E 3 (E 1 b)) ≤ (U * (d + t + 2)) ^ U :=
        aux_sym_9569 h_step_22266 aux_sym_5471 (by positivity) (by push_cast at aux_sym_9084 ⊢; nlinarith) h_step_24890
      have aux_sym_5587 : aux_sym_5258 (Sum.elim T.a T.y') ((U * (d + t + 2)) ^ U) := by
        rintro (j | j)
        exacts [(H2 (.inl j)).trans w, (H2 (.inr (j, i'))).trans w]
      obtain ⟨aux_sym_10729, aux_sym_7296, -⟩ := aux_le_lem_3008 h0 (iso _ _ _ _ h_step_33566 c2 aux_sym_10146 aux_sym_10146 (Sum.elim T.a T.y') T.y id _ _
        (aux_lem_26564 h0 D2 aux_sym_5587 (by positivity) (aux_sym_5034 (aux_sym_3620.up c2))) fun I hI aux_sym_2745 j => T.aux_mem_lem_530 hI aux_sym_2745 j)
      have aux_sym_1455 := aux_lem_25812 h0 (x := T.y) (aux_sym_10729.aux_decl_157 le_rfl fun k h j => h (.inr j)) fun j => aux_sym_7296 (.inr j)
      rw [show aux_sym_638 T.y = _ from eq_of_complex_lem_200 (aux_lem_28525 hi), aux_sym_6595] at aux_sym_1455
      have aux_sym_8197 : ((E 5 b : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (aux_sym_5034 (aux_sym_3620.up le_rfl))
      exact fun j => (aux_sym_373 h_step_22266 aux_sym_5471 ((aux_sym_1455 j).trans (by gcongr))).trans (pow_le_pow_right₀ (by linarith)
        (((aux_le_lem_461 g h_step_22266 hU.le).trans (aux_le_lem_8743 (n := 7) g (by norm_num) _)).trans (aux_le_lem_8743 (m := 0) g (Nat.zero_le _) _)))
    · have fx := r2 σ (s1 0)
      have h_step_22281 := fx _ (aux_lem_27089 cn.2.1 h_step_27860)
      obtain ⟨p₁, c, -⟩ := S.spec.aux_sym_7594 σ h_step_22281 p hp.1
      obtain ⟨-, aux_sym_4350, aux_sym_725, h_step_3822⟩ := aux_decl_138 G₀ S h𝒢 (fun i => s1 i.succ) h_step_22281 c hp aux_sym_9867
      obtain ⟨j', q', l1, aux_sym_1247, aux_sym_2187⟩ := aux_sym_8244 _ (h_step_6189.trans (aux_lt_lem_777 g _).le) _ _ (g2 σ (fun x u => fx x (aux_lem_27089 u aux_sym_10669)) _ _ _ _ gj c aux_sym_4629) id
      have := ih j' (Φ^[7] b₀) p₁ q' (by omega) (aux_sym_1247.trans ((aux_le_lem_9924 g (h_step_24890.trans hU.le)).trans (aux_le_lem_8743 g (by norm_num) _)))
        (h_step_27860.trans (aux_le_lem_8743 (m := 0) (n := 7) g (by norm_num) _)) aux_sym_2187 aux_sym_4350 ((dg.map σ).aux_decl_157 le_rfl fun k h => by
          rintro (i | i)
          · have : σ (a i) ∈ k := h (.inl i)
            rwa [show σ (a i) = a i from s1 i.succ] at this
          · rw [h_step_3822]; exact h (.inr i)) aux_sym_725
      rw [h_step_3822] at this
      exact fun j => (eq_of_ring_hom_complex_lem_8 h0 σ _).ge.trans (this j)
  obtain ⟨j, q, aux_sym_7014, aux_sym_619⟩ := st p hp.1
  have dg := (aux_le_lem_3008 h0 h_step_21207).1
  have hb := cl (R + 1) j R p q (by omega) aux_sym_7014 le_rfl aux_sym_619 hp dg aux_sym_9867
  obtain ⟨U, hU⟩ : ∃ U, U = Φ^[(R + 1) * 7] R := ⟨_, rfl⟩
  rw [← hU] at hb
  have aux_sym_1384 : E 1 R ≤ U := ((aux_le_lem_461 (m := 0) g aux_sym_7269 le_rfl).trans (aux_le_lem_8743 g (by omega) _)).trans hU.ge
  have h_step_22266 : aux_sym_6058 U := (aux_sym_3620.aux_sym_6058.E aux_sym_7269 1).mono aux_sym_1384
  have u1 : (1 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) h_step_22266
  have w := fun e (h : e ≤ U) => aux_sym_9569 h_step_22266 aux_sym_5471 (by linarith) (le_mul_of_one_le_left (by linarith) u1) h
  obtain ⟨k, aux_sym_1319, y, aux_sym_2778, y2, h_step_28263⟩ := aux_lem_26564 h0 (U := U) (t := (U * (d + t + 2)) ^ U) dg (by
      rintro (i | i)
      · exact (ha i).trans (le_trans (by rw [pow_one]; linarith) (w 1 (by exact_mod_cast u1)))
      · exact (hb i).trans (w U le_rfl)) (by positivity) (by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
      exact (aux_sym_3620.aux_sym_10407 aux_sym_7269 (Le.mono (j := 2) (Le.add (Le.aux_decl_256 hμ) (Le.mul (Le.aux_decl_256 cn.1) (Le.aux_decl_256 cn.1))))).trans aux_sym_1384)
  exact ⟨k, aux_sym_1319, y, aux_sym_2778, y2, (aux_le_lem_3820 h_step_22266 aux_sym_5471 h_step_28263).trans (pow_le_pow_right₀ (by linarith) ((aux_le_lem_461 g h_step_22266 hU.le).trans (aux_le_lem_3524 g (by omega))))⟩
theorem of_complex_lem_547 {z : ℂ} (h : aux_sym_1701 R z) : aux_sym_235 (fun _ : Unit => z) R := by
  obtain ⟨P, a, b, -, c⟩ := h
  have p0 : P.map (algebraMap ℤ ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 a
  have p1 : Polynomial.aeval z (P.map (algebraMap ℤ ℚ)) = 0 := by rwa [Polynomial.aeval_map_algebraMap]
  have i : IsIntegral ℚ z := IsAlgebraic.isIntegral ⟨_, p0, p1⟩
  have := IntermediateField.adjoin.finiteDimensional i
  exact ⟨IntermediateField.adjoin ℚ {z}, ⟨⟩, (IntermediateField.adjoin.finrank i).le.trans ((Polynomial.natDegree_le_natDegree
    (minpoly.degree_le_of_ne_zero ℚ z p0 p1)).trans (Polynomial.natDegree_map_le.trans b)), fun _ => IntermediateField.mem_adjoin_simple_self ℚ z⟩

theorem aux_sym_8578 (G₀ : AuxStruct184) (h0 : auxDef_6) : AuxNs5875.auxDef_12190 := by
  intro Φ S R U g aux_sym_7269 aux_sym_2295 cn htp aux_sym_6787 aux_sym_1032 μ hμ 𝒢 h𝒢 a d t ar p hp h_step_51675 aux_sym_9867
  classical
  obtain ⟨a1, -, t0⟩ := aux_le_lem_3008 h0 ar
  obtain ⟨k, _, aux_sym_5336, aux_sym_5555⟩ := a1.elim (of_complex_lem_547 cn.2.1)
  have := aux_sym_7288.intermediate_field_number_field_of_complex_lem k h_step_51675
  have fin := (aux_sym_7288.finrank_le_of_number_field_complex_lem k _ (aux_sym_7288.aux_lem_16176 k (aux_sym_638 (S.θ p)))).1
  obtain ⟨n, hn⟩ : ∃ n, n = (aux_sym_7288.aux_sym_8668 k (aux_sym_638 (S.θ p))).ncard := ⟨_, rfl⟩
  have n1 : 1 ≤ n := hn ▸ (Set.ncard_pos fin).2 ⟨_, RingEquiv.refl ℂ, fun _ _ => rfl, rfl⟩
  have dg : aux_sym_235 (Sum.elim a (aux_sym_638 (S.θ p))) (n * (d * R)) := ⟨_, this, (aux_sym_7288.aux_lem_17749
    (fun L c => (G₀.f.fld_1436 L c).1) k h_step_51675 hn.ge).trans (Nat.mul_le_mul_left n aux_sym_5336), by
      rintro (i | i)
      exacts [le_sup_left (a := k) (aux_sym_5555 (.inl i)), aux_sym_7288.aux_lem_16176 k _ i]⟩
  have h_step_21350 : 65536 ≤ R := aux_sym_7269
  have hb := (aux_le_lem_3008 h0 (htp μ hμ 𝒢 h𝒢 a _ t _ p hp (by
    obtain ⟨k, aux_sym_1319, y, aux_sym_2778, y2⟩ := ar
    exact ⟨k, aux_sym_1319, y, aux_sym_2778.trans ((Nat.le_mul_of_pos_right d (by omega)).trans (Nat.le_mul_of_pos_left _ n1)), y2⟩) (sum_lem_103 h0 dg) aux_sym_9867)).2.1
  have h_step_22266 : aux_sym_6058 U := le_trans aux_sym_7269 aux_sym_2295
  have g1 := h_step_22266.E 1
  have aux_sym_8753 : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) h_step_22266
  have mU : (R : ℝ) ≤ U := Nat.cast_le.2 aux_sym_2295
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (n * (d * R) : ℕ) + t + 2 := ⟨_, rfl⟩
  rw [← hY] at hb
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_step_19918 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 n1
  have aux_sym_5471 : (2 : ℝ) ≤ d + t + 2 := by linarith
  have aux_sym_6754 : ((n * (d * R) : ℕ) : ℝ) + 2 ≤ Y := by linarith
  have aux_sym_10151 : 2 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) (n * (d * R))]
  have aux_sym_9243 : Y ≤ n * (U * (d + t + 2)) := by
    have aux_sym_8407 : 1 ≤ (n : ℝ) * U := by nlinarith
    rw [hY, Nat.cast_mul, Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left mU (mul_nonneg (by linarith : (0 : ℝ) ≤ n) d0),
      mul_le_mul_of_nonneg_right aux_sym_8407 (show 0 ≤ t + 2 by linarith)]
  have aux_sym_822 : ∀ (σ : ℂ ≃+* ℂ), ∀ p' ∈ S.X, (aux_sym_638 (S.θ p') = fun i => σ (aux_sym_638 (S.θ p) i)) →
      ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 2 U * U) ∧ S.AuxStruct232 (S.sp p') N := fun σ p' m e => by
    have v2 : (2 : ℝ) ≤ (E 1 U : ℕ) := by exact_mod_cast le_trans (by norm_num) g1
    have w := aux_sym_9569 g1 aux_sym_10151 (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith)) (aux_sym_3620.aux_le_lem_6896 1 U)
    have aux_sym_3055 := aux_sym_9569 (y := Y) (e := 1) g1 aux_sym_10151 (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
      (le_trans (by norm_num) g1)
    obtain ⟨N, aux_sym_8407, aux_sym_6691⟩ := aux_sym_6787 p' m _ _ (aux_lem_26564 h0 (U := E 1 U)
      ((dg.map σ).aux_decl_157 le_rfl fun k h i => by rw [e]; exact h (.inr i))
      (fun i => by rw [e]; exact (eq_of_ring_hom_complex_lem_8 h0 σ _).trans_le ((hb (.inr i)).trans w)) (by positivity) (by
        rw [Fintype.card_prod]
        exact aux_sym_3620.aux_sym_10407 h_step_22266 (Le.mono (j := 1) (Le.mul (Le.aux_decl_256 (cn.1.trans aux_sym_2295)) (Le.aux_decl_256 (cn.1.trans aux_sym_2295))))))
    refine ⟨N, aux_sym_8407.trans ?_, aux_sym_6691⟩
    rw [pow_mul, ← aux_sym_3620.aux_eq_lem_9873 1 1 U]
    refine pow_le_pow_left₀ (by positivity) (aux_sym_373 g1 aux_sym_10151 ?_) _
    generalize ((E 1 U : ℕ) * Y) ^ E 1 U = W at aux_sym_3055 ⊢
    have aux_sym_2416 : W ≤ (E 1 U : ℕ) * W := le_mul_of_one_le_left (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right v2 (show 0 ≤ (E 1 U : ℕ) * W by linarith)]
  have ch : ∀ ξ ∈ aux_sym_7288.aux_sym_8668 k (aux_sym_638 (S.θ p)), ∃ p', aux_sym_638 (S.θ p') = ξ ∧ S.sd p' = S.sd p ∧ p' ∈ AuxNs473 S.X S.θ 𝒢 a ∧
      ¬ F.AuxNs156 S.X S.θ S.sp (AuxNs473 S.X S.θ 𝒢 a) p' ∧ ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 2 U * U) ∧ S.AuxStruct232 (S.sp p') N := by
    rintro _ ⟨σ, s, rfl⟩
    obtain ⟨p', c, -⟩ := S.spec.aux_sym_7594 σ (s _ (aux_sym_5555 (.inr ()))) p hp.1
    obtain ⟨aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_5151⟩ := aux_decl_138 G₀ S h𝒢 (fun i => s _ (aux_sym_5555 (.inl i))) (s _ (aux_sym_5555 (.inr ()))) c hp aux_sym_9867
    exact ⟨p', aux_sym_5151, aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_822 σ p' aux_sym_4350.1 aux_sym_5151⟩
  have : Nonempty S.A := ⟨p⟩
  choose! f f1 f2 aux_sym_2616 aux_sym_9157 aux_sym_3991 using ch
  have c0 : 0 < E 2 U * U := Nat.mul_pos (lt_of_lt_of_le (by norm_num) (h_step_22266.E 2)) (lt_of_lt_of_le (by norm_num) h_step_22266)
  have c1 : 2 * (E 2 U * U) ≤ E 3 U :=
    aux_sym_3620.aux_sym_302 h_step_22266 (Le.mono (j := 2) (Le.mul Le.aux_sym_373 (Le.mul (Le.aux_decl_256 le_rfl) (Le.aux_decl_256 (aux_sym_3620.aux_le_lem_6896 2 U)))))
  have aux_sym_3129 : 1 ≤ Y ^ (E 2 U * U) := one_le_pow₀ (by linarith)
  have key : (n : ℝ) ≤ Φ (E 3 U) * (⌊Y ^ (E 2 U * U)⌋₊ : ℝ) ^ (1 / ((2 * (E 2 U * U) : ℕ) : ℝ)) := by
    by_contra hc
    obtain ⟨q, m, j⟩ := aux_sym_1032 _ (aux_sym_3620.aux_sym_8093 3 aux_sym_2295) _ _ (by omega) c1 (of_mvpoly_subfield_lem_4 _ _ h𝒢 (aux_sym_3620.aux_sym_8093 3 aux_sym_2295) (a := a) (K := ⊤) fun _ => trivial) (S.sd p)
      ⌊Y ^ (E 2 U * U)⌋₊ (fin.toFinset.image f) (Nat.le_floor (by rwa [Nat.cast_one])) (fun q m => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        replace x := fin.mem_toFinset.1 x
        obtain ⟨N, aux_sym_8407, aux_sym_6691⟩ := aux_sym_3991 ξ x
        exact ⟨aux_sym_2616 ξ x, f2 ξ x, N, Nat.le_floor aux_sym_8407, aux_sym_6691⟩) (fun q m q' m' e => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        obtain ⟨aux_sym_444, x', rfl⟩ := Finset.mem_image.1 m'
        exact congrArg f ((f1 ξ (fin.mem_toFinset.1 x)).symm.trans ((eq_of_complex_lem_200 e).symm.trans
          (f1 aux_sym_444 (fin.mem_toFinset.1 x'))))) (by
        rw [Finset.card_image_of_injOn (f := f) fun ξ x aux_sym_444 x' e => (f1 ξ (fin.mem_toFinset.1 x)).symm.trans
          (by rw [e]; exact f1 aux_sym_444 (fin.mem_toFinset.1 x')), ← Set.ncard_eq_toFinset_card _ fin, ← hn]
        exact lt_of_not_ge hc)
    obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
    exact aux_sym_9157 ξ (fin.mem_toFinset.1 x) j
  have aux_sym_3958 := solve c0 h_step_19918 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith) (Nat.floor_le (by linarith)) key aux_sym_9243
  obtain ⟨N, aux_sym_8407, aux_sym_6691⟩ := aux_sym_822 (RingEquiv.refl ℂ) p hp.1 rfl
  have aux_sym_2187 := (aux_lt_lem_777 g (E 3 U)).le
  have h_step_34482 : aux_sym_6058 (Φ (E 3 U)) := (h_step_22266.E 3).mono aux_sym_2187
  have h_step_35245 := h_step_34482.E 1
  have c2 : ((Φ (E 3 U) : ℕ) : ℝ) * U ≤ E 1 (Φ (E 3 U)) := by
    exact_mod_cast aux_sym_3620.aux_sym_10407 h_step_34482 (Le.mono (j := 1) (Le.mul (Le.aux_decl_256 le_rfl) (Le.aux_decl_256 ((aux_sym_3620.aux_le_lem_6896 3 U).trans aux_sym_2187))))
  have aux_sym_10146 : Y ≤ (E 1 (Φ (E 3 U)) * (d + t + 2)) ^ 2 := (aux_sym_9243.trans (mul_le_mul_of_nonneg_right aux_sym_3958 (by positivity))).trans
    (le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right c2 (show 0 ≤ d + t + 2 by linarith)) 2))
  refine ⟨N, (aux_le_lem_3820 h_step_35245 aux_sym_5471 ?_).trans (pow_le_pow_right₀ (by linarith) ?_), aux_sym_6691⟩
  · refine ((aux_sym_8407.trans (pow_le_pow_left₀ (by linarith) aux_sym_10146 _)).trans ((pow_mul _ _ _).ge.trans
      (aux_sym_9569 h_step_35245 aux_sym_5471 (by positivity) le_rfl (aux_sym_3620.aux_sym_8093 1 (c1.trans aux_sym_2187))))).trans (le_mul_of_one_le_left (by positivity) ?_)
    exact Nat.one_le_cast.2 (le_trans (by norm_num) h_step_35245)
  · exact (aux_le_lem_461 g h_step_35245 (aux_le_lem_461 g h_step_34482 (aux_le_lem_9924 g (aux_le_lem_461 (m := 0) g h_step_22266 le_rfl)))).trans (aux_le_lem_8743 g (by norm_num) _)
end AuxNs5875.P
