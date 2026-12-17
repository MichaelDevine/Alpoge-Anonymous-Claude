import Proofs.MvPolynomial.MvpolyMatrixSubmodule58
import Proofs.MvPolynomial.MvpolyMatrixSubmodule86
import Proofs.Matrix.MatrixSubmoduleSubgroupLe
import Proofs.MvPolynomial.MvpolyPolyMatrixLe13

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.Q
open Matrix aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218 Set MvPolynomial AuxNs5875.aux_sym_8303
open aux_sym_2832.aux_sym_220 (aux_sym_840 aux_lem_14402 aux_sym_10057 aux_lem_6636 ne_zero_of_complex_lem_74)
open aux_sym_4729.B.AuxNs1994 (aux_decl_11 aux_sym_369)
open aux_sym_4729 (aux_sym_6058 A AuxStruct114 aux_sym_7604)
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_4243)
open aux_sym_3620 (E)
theorem aux_le_lem_2368 (k R : ℕ) : R ≤ A k R := aux_le_lem_6523 (m := 0) k.zero_le R
attribute [local irreducible] aux_sym_3620.E aux_sym_4729.A
section
variable {n R R' : ℕ} {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {Γ : Subgroup (aux_sym_5527 n)} {P κ : Type} [Fintype κ] {X Z : Set P} {Θ : P → κ → ℂ}
  {𝒯 : Finset (Finset κ)} {aux_sym_1043 : Set P → Prop} {σ : aux_sym_3583 n ℂ → P}
theorem aux_eq_lem_7939 (fx : aux_sym_3620.aux_sym_4831) (aux_sym_6886 : auxDef_8653) (p : μ₀ ∈ AuxNs1671.aux_sym_8060 D) (a : AuxNs1671.AuxNs326 D μ₀ Γ) (aux_sym_5355 : aux_sym_9078.F.AuxNs400 X Θ 𝒯) (s0 : aux_sym_9078.F.auxDef_10868 X (aux_sym_4243 Θ) aux_sym_1043)
    (mp : aux_sym_3340 D μ₀ Γ X Θ aux_sym_1043 σ) {c} (aux_sym_9054 : aux_sym_10647 D μ₀ Γ X Θ σ c) (up : aux_sym_10408 D μ₀ Γ X Θ σ c) :
    ∀ V, aux_sym_9078.F.aux_sym_223 (AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀) (AuxNs1671.aux_sym_4531 D.aux_decl_417 μ₀ Γ) V → aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 Θ) (aux_decl_279 X Θ σ V) ∧
      aux_decl_11 (AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀) σ (aux_decl_279 X Θ σ V) = V ∧ ∀ W, aux_sym_4123 D.aux_decl_417 μ₀ Γ V W →
        ∃ W', aux_sym_9078.F.auxDef_1201 X (aux_sym_4243 Θ) aux_sym_1043 (aux_decl_279 X Θ σ V) W' ∧ aux_decl_11 (AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀) σ W' = W := by
  have no := (fx.fld_1818 _ _ _ _ _ aux_sym_5355).1
  have hl := fun W h => (((aux_sym_6886 _ D.aux_decl_417 μ₀ p Γ a).1 W).1 h).2
  have key : ∀ W ⊆ AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀, aux_sym_2832.aux_decl_443 (Eqv D.aux_decl_417 Γ) W ⊆ W → aux_decl_11 (AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀) σ (aux_decl_279 X Θ σ W) = W := fun W s h =>
    Subset.antisymm (fun x ⟨u, _, y, v, q⟩ => h ⟨y, v, aux_iff_lem_928.2 ((mp.sep y (s v) x u).1 q)⟩)
      fun x u => ⟨s u, mp.mem (s u), x, u, aux_sym_10057 _⟩
  have aux_sym_10871 := fun W h => key W (aux_sym_840 h) (hl W h).le
  have aux_sym_8599 : AuxNs200 D.aux_decl_417 μ₀ Γ 0 (AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀) := ⟨∅, empty_subset _, by simp⟩
  have sp : ∀ S, AuxNs1671.AuxNs5216 D.aux_decl_417 μ₀ Γ S → S ⊆ AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀ ∧ aux_decl_11 (AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀) σ (aux_decl_279 X Θ σ S) = S := by
    rintro _ ⟨U, -, -, -, rfl⟩
    have s : aux_sym_2832.aux_decl_443 (Eqv D.aux_decl_417 Γ) (AuxNs1671.aux_sym_108 D.aux_decl_417 μ₀ U) ⊆ AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀ := fun x ⟨y, v, q⟩ => (hl _ (aux_sym_7613 aux_sym_8599)).le ⟨y, v.1, q⟩
    refine ⟨s, key _ s fun x ⟨y, ⟨z, v, q⟩, q'⟩ => ⟨z, v, ?_⟩⟩
    obtain ⟨γ, u, rfl⟩ := aux_iff_lem_928.1 q
    obtain ⟨γ', u', rfl⟩ := aux_iff_lem_928.1 q'
    exact aux_iff_lem_928.2 ⟨γ' * γ, mul_mem u' u, (AuxNs1671.AuxStruct23.aux_eq_lem_7710 _ _ _).symm⟩
  have sc : ∀ Y, aux_sym_9078.F.aux_sym_223 (AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀) (AuxNs1671.aux_sym_4531 D.aux_decl_417 μ₀ Γ) Y → aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 Θ) (aux_decl_279 X Θ σ Y) := fun Y y =>
    aux_lem_6636 (fun _ h => h.1) fun q u n => by
      by_cases s : q ∈ aux_decl_279 X Θ σ (AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀)
      · obtain ⟨-, x, v, w⟩ := s
        obtain ⟨F, f, f1, f2⟩ := ne_zero_of_complex_lem_74 y v fun h => n ⟨u, x, h, w⟩
        obtain ⟨δ, f'⟩ := aux_lem_3013 f
        have k : AuxNs200 D.aux_decl_417 μ₀ Γ δ _ := ⟨{F}, singleton_subset_iff.2 f', rfl⟩
        have c := aux_lem_22682 (aux_sym_9054 _ _ k)
        have o : Y ⊆ {p ∈ AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀ | ∀ f ∈ ({F} : Set _), f p = 0} := fun z i => ⟨aux_sym_840 y i, by rintro _ rfl; exact f1 z i⟩
        exact (ne_zero_of_complex_lem_74 c u fun h => f2 (((aux_sym_10871 _ (aux_sym_7613 k)).le ⟨v, (aux_lem_14402 c (mp.mem v) u w).1 h⟩).2 F rfl)).imp fun G g =>
          ⟨g.1, fun t h => g.2.1 t (aux_sym_2578 o h), g.2.2⟩
      · exact (ne_zero_of_complex_lem_74 (aux_lem_22682 (aux_sym_9054 _ _ aux_sym_8599)) u s).imp fun G g => ⟨g.1, fun t h => g.2.1 t (aux_sym_2578 (aux_sym_840 y) h), g.2.2⟩
  have aux_sym_1254 : ∀ Z, aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 Θ) Z → ∃ δ, AuxNs200 D.aux_decl_417 μ₀ Γ δ (aux_decl_11 (AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀) σ Z) := fun Z z =>
    (aux_exists_lem_57 no z).elim fun _ k => ⟨_, up _ _ k⟩
  intro V v
  have i := aux_sym_369 (X := AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀) (τ := σ) (aux_sym_995 := aux_sym_9078.F.aux_sym_223 (AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀) (AuxNs1671.aux_sym_4531 D.aux_decl_417 μ₀ Γ))
    (aux_sym_5458 := AuxNs1671.AuxNs5216 D.aux_decl_417 μ₀ Γ) (h_step_21961 := aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 Θ)) (h_step_555 := aux_sym_1043) (S := aux_decl_279 X Θ σ (AuxNs1671.aux_sym_94 D.aux_decl_417 μ₀))
    (fun Z z => (aux_sym_1254 Z z).elim fun _ => aux_sym_7613) (fun Y y => ⟨_, sc Y y, aux_sym_2578 (aux_sym_840 y), aux_sym_10871 Y y⟩)
    (fun Z Z' z z' s h q u => let ⟨t, x, v, w⟩ := s u
      (aux_lem_14402 z' (mp.mem v) t w).2 (h ⟨v, (aux_lem_14402 z (mp.mem v) t w).1 u⟩).2) no.empty no.union
    (fun Y => ⟨fun y => ⟨_, mp.aux_sym_6591.1 Y y, aux_sym_2578 (sp Y y).1, (sp Y y).2.symm⟩, fun ⟨T, t1, t2, e⟩ => by
      obtain ⟨S, s, rfl⟩ := mp.aux_sym_6591.2 T t2 t1
      rwa [e, (sp S s).2]⟩)
    (mp.aux_sym_6591.1 _ ⟨⊤, fun _ _ _ _ => trivial, le_top, ⟨μ₀, aux_sym_5862.ge (mem_connectedComponentIn p)⟩, by rw [aux_sym_5862, hl _ (aux_sym_7613 aux_sym_8599)]⟩)
    (fun T t => (s0.1 T t).1) s0.2 (fx.fld_1254 _ _ _ no).2.2.2.1 (sc V v) (aux_sym_2578 (aux_sym_840 v))
  rw [aux_sym_10871 V v] at i
  exact ⟨sc V v, aux_sym_10871 V v, fun W w => i w⟩
theorem of_complex_lem_302 {S : (κ → ℂ) → Prop} (h : aux_sym_7604 R S) (l : R ≤ R') : aux_sym_7604 R' S := fun w x w' x' e => h w x w' x' fun P Q u v =>
  e P Q ⟨u.1.trans l, fun m => aux_lem_27089 (u.2 m) l⟩ ⟨v.1.trans l, fun m => aux_lem_27089 (v.2 m) l⟩
omit [Fintype κ] in
theorem aux_sym_1601.up {f : MvPolynomial κ ℤ} (h : aux_sym_1601 R f) (l : R ≤ R') : aux_sym_1601 R' f := ⟨h.1.trans l, fun m => (h.2 m).trans (Int.ofNat_le.2 l)⟩
theorem aux_sym_9507.up {η : ℂ} (h : aux_sym_9507 R η) (l : R ≤ R') : aux_sym_9507 R' η := h.imp fun _ u => ⟨u.1, u.2.1.up l, u.2.2⟩
omit [Fintype κ] in
theorem aux_lem_397 {x y z : κ → ℂ} (h : aux_sym_5591 x y) (h' : aux_sym_5591 y z) : aux_sym_5591 x z := by
  obtain ⟨s, s0, rfl⟩ := h
  obtain ⟨t, t0, rfl⟩ := h'
  exact ⟨t * s, mul_ne_zero t0 s0, smul_smul _ _ _⟩
omit [Fintype κ] in
theorem mem_of_mvpoly_complex_lem_14 (z : aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 Θ) Z) {p x} (m : p ∈ X) (e : aux_sym_5591 (Θ p) x)
    (h : ∀ f : MvPolynomial κ ℂ, (∀ y, (∃ q ∈ Z, aux_sym_5591 (Θ q) y) → eval y f = 0) → eval x f = 0) : p ∈ Z := by_contra fun u => by
  obtain ⟨_, ⟨k, f, hk, -, rfl⟩, f1, f2⟩ := ne_zero_of_complex_lem_74 z m u
  exact f2 ((AuxNs893.P.eval_iff_of_mvpoly_complex_lem_3 hk e).1 (h f fun y ⟨q, v, w⟩ => (AuxNs893.P.eval_iff_of_mvpoly_complex_lem_3 hk w).2 (f1 q v)))
theorem aux_sym_249 (aux_sym_7755 : aux_sym_3883) (b : aux_sym_6058 R) (k : Fintype.card κ ≤ R) (m : MapsTo σ (AuxNs1671.aux_sym_94 D μ₀) X) (z : aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 Θ) Z) (d : AuxStruct245 Θ R Z)
    (l : A 20 R ≤ R') : mvpolyComplexOptionDef_6 D μ₀ (fun μ => Θ (σ μ)) R' (aux_decl_11 (AuxNs1671.aux_sym_94 D μ₀) σ Z) := by
  obtain ⟨η, a, 𝓔, e1, e2⟩ := (aux_sym_7755 κ R b k).2 _ d
  refine ⟨η, a.up l, 𝓔, fun f u => (e1 f u).up l, Set.ext fun μ => and_congr_right fun u => ⟨?_, fun h => ?_⟩⟩
  · rintro h f v x ⟨_, rfl, w⟩
    exact (e2 x).2 (fun f t => t x ⟨_, h, w⟩) f v
  · exact mem_of_mvpoly_complex_lem_14 z (m u) (aux_sym_10057 _) ((e2 _).1 fun f v => h f v _ ⟨μ, rfl, aux_sym_10057 _⟩)
theorem aux_sym_9570 (aux_sym_7755 : aux_sym_3883) (b : aux_sym_6058 R) (k : Fintype.card κ ≤ R) (d : AuxStruct245 Θ R (aux_decl_279 X Θ σ (AuxNs1671.aux_sym_94 D μ₀))) {V}
    (v : mvpolyComplexOptionDef_6 D μ₀ (fun μ => Θ (σ μ)) R' V) (l : R' ≤ R) : AuxStruct245 Θ (A 9 R) (aux_decl_279 X Θ σ V) := by
  obtain ⟨η, a, 𝓔, e1, rfl⟩ := v
  rintro w x w' x' e ⟨p, ⟨m, μ, u, q⟩, t⟩
  obtain ⟨p', ⟨m', ν, u', q'⟩, t'⟩ := of_complex_lem_302 d (aux_le_lem_2368 9 R) w x w' x' e ⟨p, ⟨m, μ, u.1, q⟩, t⟩
  have := (aux_sym_7755 κ R b k).1 η 𝓔 (a.up l) (fun f u => (e1 f u).up l) w x w' x' e fun f i s s0 =>
    u.2 f i _ ⟨μ, rfl, aux_lem_397 (aux_lem_397 q t) ⟨s, s0, rfl⟩⟩
  refine ⟨p', ⟨m', ν, ⟨u', ?_⟩, q'⟩, t'⟩
  rintro f i _ ⟨_, rfl, s, s0, rfl⟩
  obtain ⟨s', s1, rfl⟩ := aux_lem_397 q' t'
  have := this f i (s * s'⁻¹) (mul_ne_zero s0 (inv_ne_zero s1))
  rwa [mul_smul, inv_smul_smul₀ s1] at this
theorem aux_decl_124 (aux_sym_7755 : aux_sym_3883) (b : aux_sym_6058 R) (k : Fintype.card κ + 1 ≤ R) (m : MapsTo σ (AuxNs1671.aux_sym_94 D μ₀) X) (aux_sym_5355 : aux_sym_9078.F.AuxNs400 X Θ 𝒯)
    (z : aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 Θ) (aux_decl_279 X Θ σ (AuxNs1671.aux_sym_94 D μ₀))) (d : AuxStruct245 Θ R (aux_decl_279 X Θ σ (AuxNs1671.aux_sym_94 D μ₀))) (l : A 20 R ≤ R') :
    ∃ ζ, aux_sym_9507 R' ζ ∧ ∃ 𝓔 𝓧 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, aux_sym_1601 R' P) ∧ aux_decl_194 (fun μ => Θ (σ μ)) (AuxNs1671.aux_sym_94 D μ₀) =
      {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0} := by
  classical
  obtain ⟨η, a, 𝓔, e1, e2⟩ := (aux_sym_7755 κ R b (by omega)).2 _ d
  have ev : ∀ (x : κ → ℂ) i (T : Finset κ), aeval (fun o : Option κ => o.elim η x)
      (MvPolynomial.X (some i) * ∏ j ∈ T, MvPolynomial.X (some j) : MvPolynomial (Option κ) ℤ) = x i * ∏ j ∈ T, x j := fun x i T => by simp
  refine ⟨η, a.up l, 𝓔, {f | ∃ i, ∃ T ∈ 𝒯, f = MvPolynomial.X (some i) * ∏ j ∈ T, MvPolynomial.X (some j)}, ?_, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro f (u | ⟨i, T, -, rfl⟩)
    · exact (e1 f u).up l
    refine aux_sym_1601.up (R := Fintype.card κ + 1) ⟨(totalDegree_mul _ _).trans ?_, fun m => ?_⟩ (k.trans ((aux_le_lem_2368 20 R).trans l))
    · have := totalDegree_finset_prod (R := ℤ) T fun j => MvPolynomial.X (some j)
      simp only [totalDegree_X, Finset.sum_const, smul_eq_mul, mul_one] at this ⊢
      have := T.card_le_univ
      omega
    · simp only [MvPolynomial.X]
      rw [← monomial_sum_one, monomial_mul, coeff_monomial]
      split_ifs <;> simp <;> positivity
  · rintro ⟨μ, u, s, s0, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (aux_sym_5355.ne _ (m u))
    obtain ⟨T, t1, t2⟩ := aux_sym_5355.aux_sym_4076 _ (m u)
    refine ⟨(e2 _).2 fun f t => t _ ⟨_, ⟨m u, μ, u, aux_sym_10057 _⟩, s, s0, rfl⟩, _, ⟨i, T, t1, rfl⟩, ?_⟩
    rw [ev]
    exact mul_ne_zero (mul_ne_zero s0 hi) (Finset.prod_ne_zero_iff.2 fun j v => mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 j v))
  · rintro ⟨h, _, ⟨i, T, t, rfl⟩, u⟩
    rw [ev, mul_ne_zero_iff] at u
    obtain ⟨p, v, w⟩ := aux_sym_5355.image x (Function.ne_iff.2 ⟨i, u.1⟩) ⟨T, t, u.2⟩ fun k f hk o =>
      (e2 x).1 h f fun y ⟨q, v, w⟩ => (AuxNs893.P.eval_iff_of_mvpoly_complex_lem_3 hk w).2 (o q v.1)
    obtain ⟨-, μ, m', q⟩ := mem_of_mvpoly_complex_lem_14 z v w ((e2 x).1 h)
    exact ⟨μ, m', aux_lem_397 q w⟩
end
theorem aux_sym_3926 {F : ℕ → ℕ} (g : AuxStruct114 F) (hF : ∀ R, aux_sym_6058 R → F R ≤ ack 23 R) {s Q : ℕ} (h : Q ≤ F^[12] (s + 65536)) (δ : ℕ) :
    F^[9] (δ + Q) ≤ aux_sym_10288 (δ + s) := by
  have t : δ + s + 65536 + (9 + 13) ≤ ack 26 (δ + s) := by
    refine le_trans ?_ (AuxNs1125.aux_sym_1197 3 (δ + s) 23)
    have := Nat.lt_two_pow_self (n := δ + s)
    rw [ack_three, add_assoc (δ + s) 23 3, pow_add]
    omega
  refine le_trans ?_ (((AuxNs1125.fin g hF (Nat.le_add_left _ (δ + s)) (9 + 13)).trans (ack_le_ack (by norm_num) t)).trans (ack_succ_succ 25 _).ge)
  rw [Function.iterate_add_apply]
  exact g.mono.iterate 9 (AuxNs1125.L.ad g (x := δ + s + 65536) (i := 0) (j := 12) (show δ ≤ δ + s + 65536 by omega)
    (h.trans (g.mono.iterate 12 (by omega))))

def auxDef_12373 (F : ℕ → ℕ) : Prop := AuxNs1431 fun _ D μ₀ => ∀ R N, aux_sym_6058 R → aux_sym_270 D R → 0 < N → N ≤ R → ∃ (g r : ℕ) (B : AuxNs6218 g) (𝔲 : aux_sym_2832.Sub r)
  (e : AuxNs79 D μ₀ r B 𝔲), aux_sym_4141 e (F R) ∧ ∀ M Λ, AuxNs893.AuxNs34 9 g M → (F R).factorial ∣ M → e.subgroupDef_3 M Λ → ∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j
theorem aux_lem_26718 (fx : aux_sym_3620.aux_sym_4831) (aux_sym_6886 : auxDef_8653) (l1 : finrankDef_40) (h_step_21256 : AuxNs3028) (aux_sym_7755 : aux_sym_3883) (opt : auxDef_11480) (lm : complexDef_563) (aux_sym_8351 : auxDef_3621) {F : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_8744 : AuxStruct114 F)
    (hF : ∀ R, aux_sym_6058 R → F R ≤ ack 23 R) (nm : aux_sym_4729.AuxNs3439 F S) (emb : auxDef_12373 F) (grp : auxDef_13947 F) (aux_sym_3798 : auxDef_10464 F S) (hx : aux_sym_7695 F S) (rat : auxDef_4220 F S)
    (aux_sym_7318 : auxDef_5043 F) : AuxNs1028 := fun n D μ₀ N s h₀ h₁ aux_sym_3759 aux_sym_8837 => by
  have lt := aux_lt_lem_777 aux_sym_8744
  obtain ⟨g, r, B, 𝔲, e, s1, aux_sym_5807⟩ := emb n D μ₀ h₀ (s + 65536) N (Nat.le_add_left _ _) (AuxNs1125.aux_sym_8430 h₁ (Nat.le_add_right _ _)) aux_sym_3759 (by omega)
  have aux_sym_6612 := (lt (s + 65536)).le
  generalize hR : F (s + 65536) = R at s1 aux_sym_6612 aux_sym_5807
  obtain ⟨M, hM⟩ : ∃ M, M = N * (E 9 (g + 65536) + F R).factorial := ⟨_, rfl⟩
  have m0 : 0 < M := (Nat.mul_pos aux_sym_3759 (Nat.factorial_pos _)).trans_eq hM.symm
  have lv : ∀ k ≤ 9, AuxNs893.AuxNs34 k g M := fun k l => ⟨m0,
    ((Nat.factorial_dvd_factorial ((aux_sym_3620.aux_le_lem_9176 l _).trans (Nat.le_add_right _ _))).mul_left N).trans hM.symm.dvd⟩
  have aux_sym_5791 := lv 9 le_rfl
  have aux_sym_9946 : 3 ∣ M := aux_sym_5791.aux_lem_104 (by norm_num) (aux_sym_3620.aux_sym_8093 9 (by omega))
  have aux_sym_3308 : N * (F R).factorial ∣ M := (mul_dvd_mul_left N (Nat.factorial_dvd_factorial (Nat.le_add_left _ _))).trans hM.symm.dvd
  obtain ⟨Λ, gp, aux_sym_7635⟩ := grp n D μ₀ h₀ g r B 𝔲 e R s1 M m0 ((dvd_mul_left _ N).trans aux_sym_3308)
  have aux_sym_8077 := aux_sym_3620.aux_le_lem_6896 95 M
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Fintype.card (aux_sym_2832.aux_sym_3063 g r M × Fin ((S.C B.D).r M)) + 1 + (E 95 M + R) := ⟨_, rfl⟩
  have aux_sym_4493 : Q ≤ F^[12] (s + 65536) := by
    have h_step_44966 := s1.2.1
    have c0 : ∀ {y}, y ≤ s + 65536 → AuxNs1125.L F (s + 65536) 0 y := id
    have c1 : ∀ {y}, y ≤ R → AuxNs1125.L F (s + 65536) 1 y := fun h => h.trans hR.ge
    have aux_sym_2996 : AuxNs1125.L F (s + 65536) 6 M := hM ▸ (c0 (by omega)).aux_sym_255 aux_sym_8744 (AuxNs1125.L.aux_decl_347 aux_sym_8744 (AuxNs1125.L.ad aux_sym_8744 (i := 3)
      (aux_le_lem_461 aux_sym_8744 (Nat.le_add_left _ g) ((c1 (show g ≤ R by omega)).ad aux_sym_8744 (c0 (Nat.le_add_left _ _)))) ((c1 le_rfl).up aux_sym_8744)))
    have a2 : AuxNs1125.L F (s + 65536) 8 (E 95 M + R) := AuxNs1125.L.ad aux_sym_8744 (i := 7) (aux_le_lem_461 aux_sym_8744 aux_sym_5791.aux_decl_868 aux_sym_2996) (c1 le_rfl)
    have ar := c1 (show r ≤ R by omega)
    have aux_sym_4870 := c1 (show g ≤ R by omega)
    have o := c0 (show 1 ≤ s + 65536 by omega)
    refine le_trans ?_ ((((((ar.aux_sym_255 aux_sym_8744 ar).ad aux_sym_8744 o).aux_sym_255 aux_sym_8744 (aux_sym_2996.aux_sym_6979 aux_sym_8744 (aux_sym_4870.ad aux_sym_8744 aux_sym_4870))).aux_sym_255 aux_sym_8744 (a2.up aux_sym_8744)).ad aux_sym_8744 o).ad aux_sym_8744 a2)
    rw [hQ, Fintype.card_prod, Fintype.card_fin]
    exact Nat.add_le_add_right (Nat.succ_le_succ (Nat.mul_le_mul (AuxNs1125.card_lem_145 _ _ _)
      (nm.nm _ M _ (aux_lem_30134 s1.2.2.1.1 (Nat.le_add_left _ _)) ⟨m0, aux_sym_9946, by omega⟩).r)) _
  have aux_sym_4494 := fun δ {i} (l : i ≤ 9) => (aux_le_lem_8743 aux_sym_8744 l (δ + Q)).trans (aux_sym_3926 aux_sym_8744 hF aux_sym_4493 δ)
  have sq := fun y (l : Q ≤ y) => AuxNs1125.aux_sym_3644 s1 (show R ≤ y by omega)
  replace hx := fun y (l : Q ≤ y) => hx g r M y B aux_sym_5791 ⟨by omega, (sq y l).2.1⟩ (sq y l).2.2.1
  have aux_sym_8675 := fun y (l : Q ≤ y) => show aux_sym_6058 y from (sq y l).2.2.1.1.1
  have L := lm g M (lv 7 (by norm_num)) r B _ _ _ ((S.C B.D).base M m0 aux_sym_9946).1
  obtain ⟨aux_sym_4919, mp, du⟩ := aux_sym_8351 n D μ₀ h₀ g r B 𝔲 e M _ _ Λ L gp
  obtain ⟨aux_sym_9054, up⟩ := du _ (aux_sym_3798 n D μ₀ h₀ g r B 𝔲 e Q M Λ (sq Q le_rfl) aux_sym_5791 (by omega) gp)
  replace rat := rat n D μ₀ h₀ g r B 𝔲 e Q M Λ (sq Q le_rfl) aux_sym_5791 (by omega) gp
  obtain ⟨𝒯, aux_sym_5355⟩ := L.mod
  have sep := L.sep
  have alg := L.alg
  dsimp only at hx
  generalize aux_sym_2838 (aux_sym_2832.co M) ((S.C B.D).θ M) = Θ at *
  have op := aux_eq_lem_7939 fx aux_sym_6886 h₀ gp.1 aux_sym_5355 aux_sym_4919 mp aux_sym_9054 up
  have no := (fx.fld_1818 _ _ _ _ _ aux_sym_5355).1
  have le : ∀ y i, y ≤ F^[i] y := fun y i => aux_le_lem_8743 (m := 0) (n := i) aux_sym_8744 (Nat.zero_le _) y
  have a3 : ∀ y i, A 20 (F^[i] y) ≤ F^[3 + i] y := fun y i =>
    ((aux_le_lem_6523 (by norm_num) _).trans (aux_le_lem_3118 aux_sym_8744 3 _)).trans (Function.iterate_add_apply F 3 i y).ge
  have hU : ∀ y ≥ Q, ∀ U : aux_sym_5898 n, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → U ≤ Submodule.span ℚ {x ∈ U | aux_sym_4554 y x} →
      aux_sym_9078.F.aux_sym_223 (B.X r) (aux_sym_4243 Θ) (aux_decl_279 (B.X r) Θ e.σ (aux_sym_108 D μ₀ U)) ∧ AuxStruct245 Θ (F^[2] y) (aux_decl_279 (B.X r) Θ e.σ (aux_sym_108 D μ₀ U)) := fun y l U u v => by
    rcases (aux_sym_108 D μ₀ U).eq_empty_or_nonempty with z | ⟨μ, m⟩
    · rw [show aux_decl_279 (B.X r) Θ e.σ (aux_sym_108 D μ₀ U) = ∅ from eq_empty_of_forall_notMem fun _ ⟨_, _, t, _⟩ => z.le t]
      exact ⟨no.empty, fun _ _ _ _ _ ⟨_, t, _⟩ => t.elim⟩
    obtain ⟨ad, -, aux_sym_8790⟩ := (h_step_21256 n D μ₀ h₀ g r B 𝔲 e).2.2.1 U u μ m
    have c := (alg _ _ (((l1 g r B).2 _ _).1 ad).1).1.1
    rw [show aux_decl_279 (B.X r) Θ e.σ (aux_sym_108 D μ₀ U) = aux_sym_1032 M (aux_sym_179 (e.aux_sym_6587 U) (e.σ μ)) from Subset.antisymm
      (fun p ⟨a, ν, b, q⟩ => aux_subset_lem_64 (singleton_subset_iff.2 (aux_sym_8790.ge ⟨ν, b, rfl⟩)) ((sep _ (mp.mem b.1) _ a).1 q)) fun p a => by
        have aux_sym_861 := aux_sym_840 c a
        obtain ⟨γ, c1, δ, c2, p₀, aux_sym_10146, aux_sym_10046⟩ := a
        obtain ⟨ν, b, rfl⟩ := aux_sym_8790.le aux_sym_10146
        exact ⟨aux_sym_861, ν, b, (sep _ (mp.mem b.1) _ aux_sym_861).2 ⟨γ, c1, δ, c2, _, rfl, aux_sym_10046⟩⟩]
    exact ⟨c, (hx (F y) (l.trans (lt y).le)).1 _ _ ad (aux_sym_7318 n D μ₀ h₀ g r B 𝔲 e y U (sq y l) u v ⟨μ, m⟩)⟩
  have hT := fun y (l : Q ≤ y) => hU y l ⊤ (fun _ _ _ _ => trivial) fun x _ => by
    rw [pi_eq_sum_univ' x]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨trivial, fun j => ?_⟩)
    rw [Pi.single_apply]
    split_ifs <;> simp <;> omega
  simp only [aux_sym_5862] at hT
  have aux_sym_1305 := fun {i} (l : i ≤ 9) => aux_sym_4494 0 l
  simp only [zero_add] at aux_sym_1305
  have f1 : F Q ≤ aux_sym_10288 s := aux_sym_1305 (i := 1) (by norm_num)
  refine ⟨Λ, _, inferInstance, fun μ => Θ (e.σ μ), AuxNs1125.aux_sym_204 aux_sym_7635 ((aux_sym_8744.mono (by omega)).trans f1), 
    aux_sym_5807 M Λ aux_sym_5791 ((Nat.factorial_dvd_factorial (lt R).le).trans ((dvd_mul_left _ N).trans aux_sym_3308)) gp,
    ⟨le_trans (by omega) ((lt Q).le.trans f1), fun μ₁ m => ?_, ?_, fun μ m μ' m' h => ?_, fun V v => ?_,
      aux_decl_124 aux_sym_7755 (aux_sym_8675 _ (le Q 2)) (le_trans (by omega) (le Q 2)) mp.mem aux_sym_5355 (hT Q le_rfl).1 (hT Q le_rfl).2 ((a3 Q 2).trans (aux_sym_1305 (by norm_num)))⟩,
    fun ω U u v => ?_, fun Γ l a V b v c => ?_⟩
  · obtain ⟨k, aux_sym_5336, χ, f, aux_sym_5555, aux_sym_3657⟩ := rat μ₁ m
    exact ⟨k, aux_sym_5336.trans f1, χ, f, fun i => ⟨AuxNs1125.ht (aux_sym_5555 i).1 f1, (aux_sym_5555 i).2⟩, aux_sym_3657⟩
  · rintro ⟨μ, m, t, t0, z⟩
    exact aux_sym_5355.ne _ (mp.mem m) ((smul_eq_zero_iff_right t0).1 z.symm)
  · obtain ⟨_, rfl, q⟩ := h.ge ⟨μ', rfl, aux_sym_10057 _⟩
    exact (mp.sep _ m _ m').1 q
  · obtain ⟨c1, c2, -⟩ := op V (opt n D μ₀ h₀ Λ Λ V le_rfl gp.1 gp.1 v).1
    refine ⟨{f | ∀ y, (∃ q ∈ aux_decl_279 (B.X r) Θ e.σ V, aux_sym_5591 (Θ q) y) → eval y f = 0}, c2.symm.trans (Set.ext fun μ => and_congr_right fun u =>
      ⟨?_, fun h => mem_of_mvpoly_complex_lem_14 c1 (mp.mem u) (aux_sym_10057 _) fun f t => h f t _ ⟨μ, rfl, aux_sym_10057 _⟩⟩)⟩
    rintro h f t x ⟨_, rfl, w⟩
    exact t x ⟨_, h, w⟩
  · have q := (Nat.le_add_left Q ω).trans (le _ 2)
    obtain ⟨c1, c2⟩ := hU (ω + Q) (Nat.le_add_left _ _) U u (v.trans (Submodule.span_mono fun _ t => ⟨t.1, AuxNs1125.ht t.2 (Nat.le_add_right _ _)⟩))
    convert aux_sym_249 aux_sym_7755 (aux_sym_8675 _ q) (by omega) mp.mem c1 c2 ((a3 _ 2).trans (aux_sym_4494 ω (by norm_num))) using 1
    refine Set.ext fun μ => ⟨?_, fun ⟨m, _, ν, t, w⟩ => let ⟨γ, i, z⟩ := (mp.sep _ t.1 _ m).1 w; ⟨γ, i, ν, t, z⟩⟩
    rintro ⟨γ, i, ν, t, rfl⟩
    have m := AuxNs1671.AuxStruct23.aux_sym_5908.aux_sym_208 (γ := γ) (gp.1.1 γ i) t.1
    exact ⟨m, mp.mem m, ν, t, (mp.sep _ t.1 _ m).2 ⟨γ, i, rfl⟩⟩
  · obtain ⟨v', o⟩ := opt n D μ₀ h₀ Λ Γ V l gp.1 a v
    obtain ⟨c1, -, aux_sym_10146⟩ := op V v'
    have q := fun i => (Nat.le_add_left Q b).trans (le _ i)
    have aux_sym_1492 := q 2
    have aux_sym_9620 := q 4
    obtain ⟨d1, d2, d3⟩ := (hx _ (q 3)).2 _ c1 (of_complex_lem_302 (aux_sym_9570 aux_sym_7755 (aux_sym_8675 _ aux_sym_1492) (by omega) (hT _ (Nat.le_add_left Q b)).2 c
      ((Nat.le_add_right b Q).trans (le _ 2))) ((aux_sym_8744.le _).trans (aux_le_lem_9924 aux_sym_8744 le_rfl)))
    have u4 : F (F^[3] (b + Q)) ≤ F^[4] (b + Q) := aux_le_lem_9924 aux_sym_8744 le_rfl
    have i : {W | aux_sym_4123 D μ₀ Γ V W} ⊆ (fun 𝒮 => aux_decl_11 (AuxNs1671.aux_sym_94 D μ₀) e.σ (Set.sUnion 𝒮)) ''
        𝒫 {W | aux_sym_9078.F.auxDef_1201 (B.X r) (aux_sym_4243 Θ) (aux_sym_1043 M ⊥) (aux_decl_279 (B.X r) Θ e.σ V) W} := fun W w => by
      obtain ⟨𝒲, aux_sym_3055, rfl⟩ := o W w
      refine ⟨{W' | aux_sym_9078.F.auxDef_1201 (B.X r) (aux_sym_4243 Θ) (aux_sym_1043 M ⊥) (aux_decl_279 (B.X r) Θ e.σ V) W' ∧ aux_decl_11 (AuxNs1671.aux_sym_94 D μ₀) e.σ W' ∈ 𝒲}, fun _ t => t.1,
        Subset.antisymm (fun μ ⟨m, W', t, z⟩ => ⟨_, t.2, m, z⟩) fun μ ⟨W₀, t, z⟩ => ?_⟩
      obtain ⟨W', t1, rfl⟩ := aux_sym_10146 W₀ (aux_sym_3055 W₀ t)
      exact ⟨z.1, W', ⟨t1, t⟩, z.2⟩
    refine ⟨(d1.powerset.image _).subset i, (ncard_le_ncard i (d1.powerset.image _)).trans ((ncard_image_le d1.powerset).trans ?_), fun W w => ?_⟩
    · rw [ncard_powerset _ d1]
      exact le_trans (AuxNs1125.L.aux_sym_6979 aux_sym_8744 (x := b + Q) (i := 0) (j := 4) (show 2 ≤ b + Q by omega) (d2.trans u4)) (aux_sym_4494 b (by norm_num))
    obtain ⟨𝒮, t, rfl⟩ := i w
    refine aux_sym_249 aux_sym_7755 (aux_sym_8675 _ aux_sym_9620) (by omega) mp.mem ?_ (fun w x w' x' z ⟨p, ⟨W', t1, t2⟩, aux_sym_9222⟩ =>
      let ⟨p', aux_sym_8421, aux_sym_9739⟩ := of_complex_lem_302 (d3 W' (t t1)) u4 w x w' x' z ⟨p, t2, aux_sym_9222⟩; ⟨p', ⟨W', t1, aux_sym_8421⟩, aux_sym_9739⟩) ((a3 _ 4).trans (aux_sym_4494 b (by norm_num)))
    have f := d1.subset t
    clear w
    induction 𝒮, f using Set.Finite.induction_on with
    | empty => rw [sUnion_empty]; exact no.empty
    | insert _ _ ih => rw [sUnion_insert]; exact no.union _ _ (t (mem_insert _ _)).1.1 (ih fun _ u => t (mem_insert_of_mem _ u))
end AuxNs5875.Q
