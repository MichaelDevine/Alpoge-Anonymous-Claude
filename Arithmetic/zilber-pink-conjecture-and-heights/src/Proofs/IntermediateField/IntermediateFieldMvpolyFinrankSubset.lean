import Proofs.MvPolynomial.MvpolyMatrixFinrank40
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26
import Proofs.Matrix.MatrixDetFinrankIff2
import Proofs.Polynomial.PolyRingHomAlgHom5
import Proofs.Finset.ExpFinsetCardEq2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.U.IntermediateFieldMvpolyNs37
open aux_sym_6671 MvPolynomial
open aux_sym_3620 (AuxNs781 Le aux_sym_4831)
open aux_sym_9078.F (aux_sym_4243 mvpolyComplexCoeffDef_14 aux_decl_367)
variable {Y Y' κ : Type} {j : ℕ}

section
variable {𝒳 V : Set Y} {θ : Y → κ → ℂ} {𝓕 : Set (Y → ℂ)}
theorem aux_sym_840 (h : aux_sym_9078.F.aux_sym_223 𝒳 𝓕 V) : V ⊆ 𝒳 := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ a => a.1
theorem aux_sym_2698 {τ : Fin j → Y} (h : ∀ i, τ i ∈ V) (i : Fin j) {x : Y} (hx : x ∈ V) (l : Fin j) : Function.update τ i x l ∈ V := by
  rw [Function.update_apply]
  split_ifs
  exacts [hx, h l]
variable (θ)
def aux_sym_9569 (τ : Fin j → Y) (c : Fin j → κ) : ℂ := ∏ i, θ (τ i) (c i)
def aux_sym_1148 (V : Set Y) (P : MvPolynomial (Fin j → κ) ℂ) : Prop := ∃ τ : Fin j → Y, (∀ i, τ i ∈ V) ∧ eval (aux_sym_9569 θ τ) P ≠ 0
theorem aux_decl_659 {P : MvPolynomial (Fin j → κ) ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (τ : Fin j → Y) (i : Fin j) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous k ∧ ∀ x, eval (θ x) Q = eval (aux_sym_9569 θ (Function.update τ i x)) P := by
  refine ⟨aeval (fun c => C (∏ l ∈ Finset.univ.erase i, θ (τ l) (c l)) * X (c i)) P, by
    simpa only [one_mul] using hP.aeval _ fun c => isHomogeneous_C_mul_X _ _, fun x => ?_⟩
  refine (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (eval · P) (funext fun c => ?_))
  change eval (θ x) _ = _
  rw [aux_sym_9569, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, map_mul, eval_C, eval_X]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])
variable {θ}
theorem of_mvpoly_complex_lem_65 {Θ : MvPolynomial (Fin j → κ) ℂ} {k : ℕ} (hΘ : Θ.IsHomogeneous k) (nz : aux_sym_1148 θ V Θ) {S : Set Y} (s : S ⊆ V)
    (z : ∀ τ : Fin j → Y, (∀ i, τ i ∈ S) → eval (aux_sym_9569 θ τ) Θ = 0) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous k ∧ (∃ y ∈ V, eval (θ y) Q ≠ 0) ∧ ∀ y ∈ S, eval (θ y) Q = 0 := by
  by_contra hn
  have key : ∀ t : Finset (Fin j), ∃ a : Fin j → Y, (∀ i, a i ∈ V) ∧ eval (aux_sym_9569 θ a) Θ ≠ 0 ∧ ∀ i ∈ t, a i ∈ S := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact nz.imp fun a h => ⟨h.1, h.2, by simp⟩
    | insert i t _ ih =>
      obtain ⟨a, a1, a2, e⟩ := ih
      obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := aux_decl_659 θ hΘ a i
      by_contra hc
      refine hn ⟨Q, aux_sym_1323, ⟨a i, a1 i, by rwa [aux_sym_1492, Function.update_eq_self]⟩, fun x hx => by_contra fun x0 =>
        hc ⟨_, aux_sym_2698 a1 i (s hx), aux_sym_1492 x ▸ x0, fun l hl => ?_⟩⟩
      rw [Function.update_apply]
      split_ifs with h
      exacts [hx, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, -, a2, e⟩ := key Finset.univ
  exact a2 (z a fun i => e i (Finset.mem_univ i))
theorem aux_le_lem_9893 (n1 : aux_sym_9078.F.aux_sym_10678) (no : aux_sym_9078.F.AuxStruct322 𝒳 𝓕) (aux_sym_1043 : Set Y → Prop) {W₀ : Set Y} (h : aux_sym_9078.F.auxDef_14139 𝒳 𝓕 W₀) (s : W₀ ⊆ V) :
    ∃ W, W₀ ⊆ W ∧ aux_sym_9078.F.auxDef_1201 𝒳 𝓕 aux_sym_1043 V W ∧ aux_sym_9078.F.aux_sym_3781 𝒳 𝓕 aux_sym_1043 W ≤ aux_sym_9078.F.aux_sym_3781 𝒳 𝓕 aux_sym_1043 W₀ := by
  have aux_sym_2926 : BddAbove (aux_sym_9078.F.dim 𝒳 𝓕 '' {W | aux_sym_9078.F.auxDef_14139 𝒳 𝓕 W ∧ W₀ ⊆ W ∧ W ⊆ V ∧ aux_sym_9078.F.aux_sym_3781 𝒳 𝓕 aux_sym_1043 W ≤ aux_sym_9078.F.aux_sym_3781 𝒳 𝓕 aux_sym_1043 W₀}) :=
    ⟨aux_sym_9078.F.dim 𝒳 𝓕 V, by rintro _ ⟨W, u, rfl⟩; exact (n1 Y 𝒳 𝓕 no).2.2.2.1 _ _ u.2.2.1⟩
  obtain ⟨W, ⟨aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648⟩, e⟩ := Nat.sSup_mem (by exact ⟨_, W₀, ⟨h, subset_rfl, s, le_rfl⟩, rfl⟩) aux_sym_2926
  refine ⟨W, aux_sym_2416, ⟨aux_sym_3055, aux_sym_9490, fun W' u v w => lt_of_le_of_lt aux_sym_4648 (not_le.1 fun z => ?_)⟩, aux_sym_4648⟩
  exact absurd (((n1 Y 𝒳 𝓕 no).2.2.2.2 W aux_sym_3055).2 W' u v) (not_lt.2 ((le_csSup aux_sym_2926 ⟨W', ⟨u, aux_sym_2416.trans v.le, w, z⟩, rfl⟩).trans e.ge))
variable (hV : aux_sym_9078.F.auxDef_14139 𝒳 (aux_sym_4243 θ) V)
include hV
theorem both {P Q : MvPolynomial κ ℂ} {k l : ℕ} (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous l) {a b : Y} (ha : a ∈ V) (hb : b ∈ V)
    (pa : eval (θ a) P ≠ 0) (aux_sym_5581 : eval (θ b) Q ≠ 0) : ∃ x ∈ V, eval (θ x) P ≠ 0 ∧ eval (θ x) Q ≠ 0 := by
  have cl : ∀ {P : MvPolynomial κ ℂ} {k : ℕ}, P.IsHomogeneous k → aux_sym_9078.F.aux_sym_223 𝒳 (aux_sym_4243 θ) {τ ∈ 𝒳 | eval (θ τ) P = 0} := fun {P k} h =>
    ⟨{fun τ => eval (θ τ) P}, Set.singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  by_contra hn
  rcases hV.2.2 _ _ (cl hP) (cl hQ) (fun x hx => by
    by_cases e : eval (θ x) P = 0
    · exact Or.inl ⟨aux_sym_840 hV.1 hx, e⟩
    · exact Or.inr ⟨aux_sym_840 hV.1 hx, by_contra fun e' => hn ⟨x, hx, e, e'⟩⟩) with h | h
  exacts [pa (h ha).2, aux_sym_5581 (h hb).2]
theorem of_mvpoly_complex_lem_64 {P Q : MvPolynomial (Fin j → κ) ℂ} {k l : ℕ} (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous l) (p : aux_sym_1148 θ V P)
    (q : aux_sym_1148 θ V Q) : aux_sym_1148 θ V (P * Q) := by
  have key : ∀ s : Finset (Fin j), ∃ a b : Fin j → Y, (∀ i, a i ∈ V) ∧ (∀ i, b i ∈ V) ∧
      eval (aux_sym_9569 θ a) P ≠ 0 ∧ eval (aux_sym_9569 θ b) Q ≠ 0 ∧ ∀ i ∈ s, a i = b i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := p
      obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := q
      exact ⟨a, b, a1, aux_sym_8407, a2, aux_sym_6691, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, b, a1, aux_sym_8407, a2, aux_sym_6691, e⟩ := ih
      obtain ⟨P', p1, p2⟩ := aux_decl_659 θ hP a i
      obtain ⟨Q', aux_sym_1323, aux_sym_1492⟩ := aux_decl_659 θ hQ b i
      obtain ⟨x, hx, x1, aux_sym_9368⟩ := both hV p1 aux_sym_1323 (a1 i) (aux_sym_8407 i) (by rwa [p2, Function.update_eq_self]) (by rwa [aux_sym_1492, Function.update_eq_self])
      refine ⟨_, _, aux_sym_2698 a1 i hx, aux_sym_2698 aux_sym_8407 i hx, p2 x ▸ x1, aux_sym_1492 x ▸ aux_sym_9368, fun l hl => ?_⟩
      simp only [Function.update_apply]
      split_ifs with h
      exacts [rfl, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, b, a1, -, a2, aux_sym_6691, e⟩ := key Finset.univ
  obtain rfl : a = b := funext fun i => e i (Finset.mem_univ i)
  exact ⟨a, a1, by rw [map_mul]; exact mul_ne_zero a2 aux_sym_6691⟩
theorem aux_lem_25523 (η : Y' → (Fin j → κ) → ℂ) (d : ℕ) (t : Finset (Set Y'))
    (h : ∀ W ∈ t, ∃ P, AuxNs781 Set.univ d P ∧ aux_sym_1148 θ V P ∧ ∀ T ∈ W, eval (η T) P = 0) : ∃ (Θ : MvPolynomial (Fin j → κ) ℂ) (k : ℕ),
      k ≤ t.card * d ∧ Θ.IsHomogeneous k ∧ aux_sym_1148 θ V Θ ∧ ∀ W ∈ t, ∀ T ∈ W, eval (η T) Θ = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hV.2.1
    exact ⟨1, 0, Nat.zero_le _, isHomogeneous_one _ _, ⟨fun _ => x, fun _ => hx, by simp⟩, by simp⟩
  | insert W t hW ih =>
    obtain ⟨Θ, k, a1, a2, a3, aux_sym_6438⟩ := ih fun W' m => h W' (Finset.mem_insert_of_mem m)
    obtain ⟨P, ⟨⟨l, aux_sym_8407, aux_sym_6691⟩, -⟩, aux_sym_5404, aux_sym_9087⟩ := h W (Finset.mem_insert_self _ _)
    refine ⟨Θ * P, k + l, by rw [Finset.card_insert_of_notMem hW, add_mul, one_mul]; omega, a2.mul aux_sym_6691,
      of_mvpoly_complex_lem_64 hV a2 aux_sym_6691 a3 aux_sym_5404, fun W' m T hT => ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.1 m with rfl | m
    · rw [aux_sym_9087 T hT, mul_zero]
    · rw [aux_sym_6438 W' m T hT, zero_mul]
end

theorem aux_le_lem_5141 (k x : ℕ) : aux_sym_3620.aux_sym_8248 k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, aux_sym_3620.aux_eq_lem_13993, pow_add]
    have h1 : 2 ^ aux_sym_3620.aux_sym_8248 k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ aux_sym_3620.aux_sym_8248 k x = z at h1 ⊢
    omega
theorem aux_le_lem_2368 {k R a : ℕ} (B : aux_sym_6058 R) (h : Le k R a) (u : k ≤ R) : a ≤ A 1 R :=
  ((h B).trans (aux_le_lem_5141 k R)).trans (((ack_mono_right 4 (((show R + k ≤ 2 * R + 3 by omega).trans (ack_two R).ge).trans
    (ack_mono_left R (show 2 ≤ 4 + 1 by norm_num)))).trans (ack_succ_succ 4 R).ge).trans (ack_succ_right_le_ack_succ_left (4 + 1) R))

structure aux_sym_5458 (D : AuxStruct54) (θ : aux_sym_3583 D.n ℝ → κ → ℂ) : Prop where
  mono : ∀ W W', W ⊆ W' → aux_sym_3558 D θ W ≤ aux_sym_3558 D θ W'
  al : ∀ U y, D.aux_sym_5787 U y → aux_sym_9078.F.aux_sym_223 D.X (aux_sym_4243 θ) (aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 U y)) ∧ aux_sym_3558 D θ (aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 U y)) = D.aux_sym_5355 U y
  sp : ∀ S, D.aux_sym_1043 S ↔ ∃ U y, D.aux_sym_7570 U y ∧ S = aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 U y)
  le : ∀ p ∈ D.X, IsLeast {S | D.aux_sym_1043 S ∧ p ∈ S} (D.aux_sym_3023 p)
variable {D : AuxStruct54} {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {p q : aux_sym_3583 D.n ℝ} {W : Set (aux_sym_3583 D.n ℝ)} {U : aux_sym_5898 D.n}
theorem aux_lem_23106 (f : aux_sym_4831) (bs : auxDef_369) (aux_sym_1389 : auxDef_4396) (alg : aux_sym_6671.auxDef_9491) (t0 : aux_sym_6671.F.auxDef_4846) [Fintype κ] {𝒯} (aux_sym_1403 : aux_sym_9078.F.AuxNs400 D.X θ 𝒯)
    (h : ∀ W, aux_sym_2902.aux_sym_995 D 3 W ↔ aux_sym_9078.F.aux_sym_223 D.X (aux_sym_4243 θ) W) : aux_sym_5458 D θ := by
  obtain ⟨r, θ', h_step_53088, b⟩ := bs D 3 three_pos dvd_rfl
  have e : aux_sym_9078.F.aux_sym_223 D.X (aux_sym_4243 θ) = aux_sym_9078.F.aux_sym_223 D.X (aux_sym_4243 θ') := funext fun W =>
    propext ((h W).symm.trans (aux_sym_1389 D 3 _ θ' h_step_53088 three_pos dvd_rfl b W).symm)
  have d : ∀ W, aux_sym_9078.F.dim D.X (aux_sym_4243 θ) W = aux_sym_9078.F.dim D.X (aux_sym_4243 θ') W := fun W => by simp only [aux_sym_9078.F.dim, aux_sym_9078.F.aux_decl_20, aux_sym_9078.F.auxDef_14139, e]
  obtain ⟨t1, t2⟩ := t0 D 3 _ θ' h_step_53088 three_pos dvd_rfl b rfl
  exact ⟨(f.fld_1254 _ _ _ (f.fld_1818 _ _ _ _ _ aux_sym_1403).1).2.2.2.1, fun U y n => let ⟨u, v⟩ := alg D 3 _ θ' h_step_53088 three_pos dvd_rfl b U y n
    ⟨(congrFun e _).mpr u.1, (d _).trans v⟩, t1, fun p m => (t2 p m).1⟩
theorem top (h : p ∈ D.X) : D.aux_sym_7570 ⊤ p ∧ D.X ⊆ aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 ⊤ p) :=
  ⟨⟨h, fun _ _ _ _ => trivial, L.aux_lem_29828⟩, fun _ m => aux_sym_122.subset_of_subgroup_lem_4 _ _ ⟨m, L.aux_lem_29828⟩⟩
variable (s : aux_sym_5458 D θ)
include s
theorem aux_sym_5458.aux_decl_316 (h : p ∈ D.X) : aux_sym_3558 D θ (D.aux_sym_3023 p) = D.sd p := (s.al _ p (L.aux_lem_4423 (L.aux_lem_32166 h))).2
theorem aux_sym_5458.low (h : p ∈ W) (w : W ⊆ D.X) : (D.sd p : ℤ) - aux_sym_3558 D θ W ≤ aux_sym_3724 D θ W := by
  obtain ⟨S, s1, s2, aux_sym_7098⟩ := Nat.sInf_mem (s := {n | ∃ S, D.aux_sym_1043 S ∧ W ⊆ S ∧ aux_sym_9078.F.dim D.X (aux_sym_4243 θ) S = n})
    ⟨_, _, (s.sp _).2 ⟨_, _, (top (w h)).1, rfl⟩, w.trans (top (w h)).2, rfl⟩
  exact sub_le_sub_right (Nat.cast_le.2 (((s.aux_decl_316 (w h)).ge.trans (s.mono _ _ ((s.le p (w h)).2 ⟨s1, s2 h⟩))).trans aux_sym_7098.le)) _
theorem aux_sym_5458.up (a : D.aux_sym_7570 U p) (w : W ⊆ aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 U p)) : aux_sym_3724 D θ W ≤ D.aux_sym_5355 U p - aux_sym_3558 D θ W :=
  sub_le_sub_right (Nat.cast_le.2 (Nat.sInf_le (s := {n | ∃ S, D.aux_sym_1043 S ∧ W ⊆ S ∧ aux_sym_9078.F.dim D.X (aux_sym_4243 θ) S = n})
    ⟨_, (s.sp _).2 ⟨_, _, a, rfl⟩, w, (s.al _ _ (L.aux_lem_4423 a)).2⟩)) _
theorem aux_sym_5458.aux_lem_26632 (h : p ∈ D.X) (h' : q ∈ D.X) (o : p ∈ aux_sym_1032 (D.aux_sym_5807 3) {q}) : D.sd p ≤ D.sd q :=
  let ⟨γ, u, _, v, w⟩ := o
  ((s.aux_decl_316 h).ge.trans (s.mono _ _ ((s.le p h).2 ⟨(s.le q h').1.1, γ, u, q, aux_sym_122.aux_mem_lem_1481 h', w.trans (congrArg _ v)⟩))).trans (s.aux_decl_316 h').le
theorem aux_sym_5458.aux_sym_4696 [Fintype κ] (aux_sym_3657 : aux_sym_9078.F.aux_sym_5953) (c : aux_sym_9078.F.aux_sym_223 D.X (aux_sym_4243 θ) W) : ∃ t : Set ℂ, t.Countable ∧ ∀ K : Subfield ℂ, t ⊆ K →
    ∀ S ∈ insert W {S | D.aux_sym_1043 S}, ∀ p ∈ S, aux_decl_367 D.X θ K p ⊆ S := by
  have : Countable (aux_sym_5898 D.n) := Function.Surjective.countable (f := fun t : Finset (aux_sym_3583 D.n ℚ) => Submodule.span ℚ (t : Set (aux_sym_3583 D.n ℚ)))
    fun U => IsNoetherian.noetherian U
  choose! t ht using fun S (m : S ∈ insert W {S | D.aux_sym_1043 S}) => (((aux_sym_3657 _ κ D.X θ).1 S) (m.elim (fun e => e ▸ c) fun m =>
    let ⟨_, _, a, e⟩ := (s.sp S).1 m; e ▸ (s.al _ _ (L.aux_lem_4423 a)).1)).1
  refine ⟨⋃ S ∈ insert W {S | D.aux_sym_1043 S}, ↑(t S), Set.Countable.biUnion (Set.Countable.insert _ (Set.Countable.mono (s₁ := {S | D.aux_sym_1043 S})
    (fun S m => m.imp fun _ e => e.2.2.symm) (Set.countable_range fun U => aux_sym_1032 (D.aux_sym_5807 3) (aux_sym_108 D.L D.y₀ U)))) fun S _ => (t S).countable_toSet,
    fun K h S m p u x w => ?_⟩
  obtain ⟨T, t1, t2⟩ := ht S m
  refine t2.ge ⟨w.1, fun f v => w.2 f ?_ ((t2.le u).2 f v)⟩
  obtain ⟨k, P, a, b, e⟩ := t1 v
  exact ⟨k, P, a, fun n => Subfield.closure_le.2 ((Set.subset_biUnion_of_mem (u := fun S => (t S : Set ℂ)) m).trans h) (b n), e⟩
omit s

theorem aux_lem_15213 (f : aux_sym_4831) (bs : auxDef_369) (aux_sym_1389 : auxDef_4396) (alg : aux_sym_6671.auxDef_9491) (t0 : aux_sym_6671.F.auxDef_4846) (aux_sym_5791 : aux_sym_6671.F.aux_sym_10759) (aux_sym_9088 : aux_sym_6671.F.AuxNs5361) (aux_sym_10402 : auxDef_4279) (up : AuxStruct134)
    (low : auxDef_9967) (gen : aux_sym_8992) : aux_sym_4376 := fun D E j e C aux_sym_9551 μ R V Z hR hM hj hV aux_sym_5944 h_step_46414 aux_sym_5989 ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337⟩ => by
  classical
  obtain ⟨⟨𝒯, aux_sym_1403⟩, dq, cl, aux_sym_6407⟩ := aux_sym_10402 D E j e C aux_sym_9551
  have b := (C.base 3 three_pos dvd_rfl).1
  have h_step_31792 := aux_lem_23106 f bs aux_sym_1389 alg t0 b.model fun W => (aux_sym_1389 D 3 _ _ _ three_pos dvd_rfl b W).symm
  have aux_sym_4639 := aux_lem_23106 f bs aux_sym_1389 alg t0 aux_sym_1403 cl
  replace up := up D E j e C aux_sym_9551
  replace low := low D E j e C aux_sym_9551
  replace gen := gen D E j e C aux_sym_9551
  have e0 : ∀ p, aux_sym_178 e (C.θ 3) (aux_sym_3452 e p) = aux_sym_9569 (C.θ 3) p := fun p => funext fun c => by simp only [aux_sym_178, aux_sym_3452, aux_sym_9569, Equiv.symm_apply_apply]
  have c0 : Fintype.card (Fin j → Fin (C.r 3)) ≤ R := by simpa using hM
  have aux_sym_768 := fun p => (aux_sym_9551.2.1 p).2
  beta_reduce at gen
  generalize aux_sym_178 e (C.θ 3) = η at *
  obtain ⟨t, t1, t2⟩ := aux_sym_4639.aux_sym_4696 f.fld_560 aux_sym_5944
  obtain ⟨K, K1, K2, aux_sym_5953⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K ∧ t ⊆ K := by
    have : Countable (Subfield.closure t) := Cardinal.mk_le_aleph0_iff.1
      ((Subfield.cardinalMk_closure_le_max _).trans (max_le t1.le_aleph0 le_rfl))
    exact ⟨_, aux_sym_3620.aux_sym_4146.complex_of_subfield_lem_5 (Subfield.closure t), aux_sym_3620.aux_sym_4146.complex_of_subfield_lem _, fun x m =>
      IntermediateField.algebraMap_mem _ (⟨x, Subfield.subset_closure m⟩ : Subfield.closure t)⟩
  have aux_sym_966 := fun p m => t2 K aux_sym_5953 _ (Or.inr (aux_sym_4639.le p m).1.1) p (aux_sym_4639.le p m).1.2
  have sV := aux_sym_840 hV.1
  obtain ⟨x, hx⟩ := hV.2.1
  have ex : ∃ k, ∃ U y, D.aux_sym_5787 U y ∧ V ⊆ aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 U y) ∧ D.aux_sym_5355 U y = k :=
    ⟨_, ⊤, x, L.aux_lem_4423 (top (sV hx)).1, sV.trans (top (sV hx)).2, rfl⟩
  obtain ⟨U, y₀, n, hl, aux_sym_6527⟩ := Nat.find_spec ex
  obtain ⟨p₀, g1, g2, -⟩ := gen (fun _ => V) K K1 K2 fun _ => hV
  have lo := low V p₀ _ hV (fun i => (g1 i).1) (fun U' y a b => Nat.find_min' ex ⟨U', y, a, b, rfl⟩)
    fun τ h => aux_sym_966 _ (aux_sym_768 p₀ fun i => sV (g1 i).1) (g2 τ h)
  rw [← aux_sym_6527] at lo
  obtain ⟨Θ, k, u1, aux_sym_8753, aux_sym_10939, u4⟩ := aux_lem_25523 hV η ((R + 2) ^ AuxNs893.A.aux_sym_2730 (Fintype.card (Fin j → Fin (C.r 3))))
    (aux_sym_9003.toFinset.filter fun W => aux_sym_3452 e p₀ ∉ W) fun W m => by
    obtain ⟨m1, aux_sym_1112⟩ := Finset.mem_filter.1 m
    have aux_sym_9946 := aux_sym_9003.mem_toFinset.1 m1
    obtain ⟨𝒢, c1, c2⟩ := AuxNs893.A.aux_sym_1960 f aux_sym_1403 aux_sym_9946.1 (Nat.add_le_add_right c0 2) fun c =>
      let ⟨_, P, a, b, ⟨⟨k, u, v⟩, w⟩, z⟩ := aux_sym_2337 W aux_sym_9946 c
      ⟨P, b, ⟨⟨k, (u.trans (Nat.cast_le.1 a)).trans le_self_add, v⟩, w⟩, z⟩
    by_contra hc
    exact aux_sym_1112 (c2.superset ⟨aux_sym_768 p₀ fun i => sV (g1 i).1, fun P hP => by_contra fun P0 =>
      hc ⟨P, c1 P hP, ⟨p₀, fun i => (g1 i).1, e0 p₀ ▸ P0⟩, fun T hT => (c2.subset hT).2 P hP⟩⟩)
  obtain ⟨Q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := of_mvpoly_complex_lem_65 aux_sym_8753 aux_sym_10939 (S := {y | ∃ W, (aux_sym_8288 D (C.θ 3) W ∧ W ⊆ V ∧ aux_sym_3724 D (C.θ 3) W < aux_sym_3724 D (C.θ 3) V) ∧ y ∈ W})
    (fun _ ⟨_, a, b⟩ => a.2.1 b) fun τ hτ => by
    choose W hW hτ using hτ
    obtain ⟨p, h1, h2, h3⟩ := gen W K K1 K2 fun i => (hW i).1
    have aux_sym_1632 := fun i => (hW i).2.1 (h1 i).1
    have bp := aux_sym_768 p fun i => sV (aux_sym_1632 i)
    obtain ⟨W', aux_sym_2416, aux_sym_3055, aux_sym_9490⟩ := aux_le_lem_9893 f.fld_1254 (f.fld_1818 _ _ _ _ _ aux_sym_1403).1 E.aux_sym_1043 ((f.fld_1557 _ _ _ _ _ aux_sym_1403).2 dq K K2 _ bp).1
      (t2 K aux_sym_5953 Z (Or.inl rfl) _ (h_step_46414 p aux_sym_1632))
    rw [← e0]
    refine u4 W' (Finset.mem_filter.2 ⟨aux_sym_9003.mem_toFinset.2 aux_sym_3055, fun m => ?_⟩) _ (aux_sym_2416 (h2 τ hτ))
    choose γ aux_sym_6612 q r1 r2 using fun i => hl (aux_sym_1632 i)
    have e1 := aux_sym_4639.aux_lem_26632 bp (aux_sym_768 q fun i => (r1 i).1) ((aux_sym_6407 q p).2 fun i => ⟨γ i, aux_sym_6612 i, _, rfl, r2 i⟩)
    have u := up U y₀ q n r1
    have s1 : ∑ i, (Module.finrank ℂ ↥(D.slice U (q i) ⊓ D.slice (D.aux_decl_364 (q i)) (q i)) + (aux_sym_3558 D (C.θ 3) V + 1)) ≤
        ∑ i, (aux_sym_3558 D (C.θ 3) (W i) + D.aux_sym_5355 U y₀) := Finset.sum_le_sum fun i _ => by
      obtain ⟨a1, a2⟩ := (aux_sym_5791 D U y₀ n).1 _ (r1 i)
      obtain ⟨a3, aux_sym_6438⟩ := (aux_sym_9088 D U (q i)).2 a1
      have a := h_step_31792.up a3 (W := V) fun y m => let ⟨δ, u, z, v, w⟩ := hl m
        ⟨δ, u, z, ⟨v.1, aux_sym_122.aux_sym_7129 le_sup_left ((aux_sym_122.aux_eq_lem_15017 (r1 i).2).ge v).2⟩, w⟩
      have b := h_step_31792.low (h1 i).1 ((hW i).2.1.trans sV)
      have c := (hW i).2.2
      have d := h_step_31792.aux_lem_26632 (r1 i).1 (sV (aux_sym_1632 i)) ⟨(γ i)⁻¹, inv_mem (aux_sym_6612 i), _, rfl, by rw [r2 i, ← aux_sym_122.aux_sym_10662, inv_mul_cancel, aux_sym_122.aux_sym_324]⟩
      omega
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_add, mul_one] at s1
    have a := (aux_sym_4639.low m (aux_sym_840 aux_sym_3055.1.1)).trans (aux_sym_9490.trans (aux_sym_4639.up (L.aux_lem_32166 bp) (aux_sym_966 _ bp)))
    have b := aux_sym_5989 W' aux_sym_3055.2.1 aux_sym_3055.1
    rw [show E.aux_sym_5355 (E.aux_decl_364 (aux_sym_3452 e p)) (aux_sym_3452 e p) = E.sd (aux_sym_3452 e p) from rfl] at a
    omega
  refine ⟨Q, ⟨⟨k, u1.trans (aux_le_lem_2368 (k := 8) hR (Le.mul (Le.aux_decl_256 ((Finset.card_filter_le _ _).trans ?_))
    (Le.pow (Le.add (Le.aux_decl_256 le_rfl) Le.aux_sym_373) (Le.mul (Le.pow Le.aux_sym_373 (Le.mul (Le.add (Le.aux_decl_256 c0) Le.aux_sym_373) (Le.add (Le.aux_decl_256 c0) Le.aux_sym_373)))
      (Le.pow (Le.add (Le.aux_decl_256 c0) Le.aux_sym_373) Le.aux_sym_373)))) (le_trans (by norm_num) hR)), aux_sym_1323⟩, fun _ => trivial⟩, aux_sym_1492,
    fun W a b c y m => aux_sym_4257 y ⟨W, ⟨a, b, c⟩, m⟩⟩
  rwa [Nat.cast_le, Set.ncard_eq_toFinset_card _ aux_sym_9003] at aux_sym_6212

end aux_sym_4729.U.IntermediateFieldMvpolyNs37
