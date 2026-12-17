import Proofs.Matrix.MatrixDetFinrank26

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.AuxNs4929
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_6671.aux_sym_4504.K aux_sym_6671.L aux_sym_6671.aux_sym_5162.Q Filter Topology
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open Lie (AuxNs120)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxStruct242} {E : aux_sym_2504 s D} {q c : aux_sym_5046 s.s.N ℂ} {x y : aux_sym_3583 D.n ℝ} {Z a z : aux_sym_3583 s.s.N ℂ} {Λ : aux_sym_5566.AuxStruct24 s.l}
  {U : aux_sym_5898 D.n} {t : aux_sym_3583 D.n ℤ} {N M : ℕ} {θ : aux_sym_5046 D.n ℚ} {K : IntermediateField ℚ ℂ} {g : AuxNs6498.DerivationMatrixDetStruct C s.s K N} {ξ : g.R →+* ℂ}

theorem aux_sym_7358 {n : ℕ} {A B : aux_sym_5046 n ℚ} (h : B ∈ Algebra.adjoin ℚ {A}) {l r : ℚ} (k : ∀ a, A *ᵥ a = l • a → B *ᵥ a = r • a)
    (o : Fin n → ∃ a ≠ 0, A *ᵥ a = l • a) {F : Type} [Field F] [CharZero F] {m : ℕ} {E : Matrix (Fin m) (Fin n) F} {A' : aux_sym_5046 m F}
    (c : ∀ a, E *ᵥ A.map Rat.cast *ᵥ a = A' *ᵥ E *ᵥ a) {a} (e : A' *ᵥ E *ᵥ a = (l : F) • E *ᵥ a) : E *ᵥ B.map Rat.cast *ᵥ a = (r : F) • E *ᵥ a := by
  obtain ⟨r', h⟩ : ∃ r : ℚ, ∀ (F : Type) [Field F] [CharZero F] (m : ℕ) (E : Matrix (Fin m) (Fin n) F) (A' : aux_sym_5046 m F),
      (∀ a, E *ᵥ A.map Rat.cast *ᵥ a = A' *ᵥ E *ᵥ a) → ∀ a, A' *ᵥ E *ᵥ a = (l : F) • E *ᵥ a → E *ᵥ B.map Rat.cast *ᵥ a = (r : F) • E *ᵥ a := by
    clear k
    induction h using Algebra.adjoin_induction with
    | mem x e => exact ⟨l, fun F _ _ m E A' c a h => by rw [show x = A from e, c, h]⟩
    | algebraMap r => exact ⟨r, fun F _ _ m E A' c a h => by
        rw [← mulVec_smul, algebraMap_eq_diagonal, diagonal_map Rat.cast_zero]
        exact congrArg _ (funext fun i => mulVec_diagonal _ _ i)⟩
    | add x y _ _ u v => exact u.elim fun r u => v.elim fun r' v => ⟨r + r', fun F _ _ m E A' c a h => by
        rw [Matrix.map_add _ Rat.cast_add, add_mulVec, mulVec_add, u F m E A' c a h, v F m E A' c a h, Rat.cast_add, add_smul]⟩
    | mul x y _ _ u v => exact u.elim fun r u => v.elim fun r' v => ⟨r * r', fun F _ _ m E A' c a h => by
        have v := v F m E A' c a h
        rw [show (x * y).map Rat.cast = x.map Rat.cast * y.map Rat.cast from Matrix.map_mul (f := Rat.castHom F), ← mulVec_mulVec,
          u F m E A' c _ (by rw [v, mulVec_smul, h, smul_comm]), v, smul_smul, Rat.cast_mul]⟩
  obtain i | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (Fin n)
  · rw [← mulVec_smul]; exact congrArg _ (Subsingleton.elim _ _)
  obtain ⟨b, aux_sym_3389, u⟩ := o i
  have := h ℚ n 1 A (fun a => by rw [one_mulVec, one_mulVec]; rfl) b (by rwa [one_mulVec])
  rw [one_mulVec, one_mulVec] at this
  exact smul_left_injective ℚ aux_sym_3389 (this.symm.trans (k b u)) ▸ h F m E A' c a e
theorem aux_decl_282 (F : Type) [Field F] [CharZero F] (t : aux_sym_3583 D.n ℤ) : (ad D.L ℚ (aux_sym_7755 t)).map Rat.cast = ad D.L F fun i => t i := by
  ext; simp [ad, Matrix.sum_apply, aux_sym_7755]
theorem aux_lem_313 (G : AuxStruct27 D U t y) : ad D.L ℝ y *ᵥ aux_sym_8218 (aux_sym_7755 t) = 0 := by
  rw [aux_eq_lem_10312, neg_eq_zero, show aux_sym_8218 (aux_sym_7755 t) = fun i => (t i : ℝ) from funext fun i => Rat.cast_intCast _, ← aux_decl_282]
  refine (Submodule.span_le (p := LinearMap.ker (mulVecLin _))).2 ?_ G.1.2.2
  rintro _ ⟨b, m, rfl⟩
  exact funext fun i => ((Rat.castHom ℝ).map_mulVec _ b i).symm.trans (by rw [G.2.2.1 b m]; simp)
theorem aux_decl_336 (p : AuxNs30 s E 0 y) (h : q * E = c * E) : q = c := by
  obtain ⟨S, u⟩ := (aux_sym_1498.1 p).2.1
  exact Matrix.ext_of_mulVec_single fun i => by rw [← u.aux_sym_4847 (Pi.single i 1), mulVec_mulVec, h, ← mulVec_mulVec]
theorem aux_sym_5344 (T : aux_sym_4578 D t θ M) (p : AuxNs30 s E 0 y) (h : ad D.L ℝ y *ᵥ aux_sym_8218 (aux_sym_7755 t) = 0) : aux_sym_79 θ y = y ∧ ∃ c, AuxNs120 s.H.L c ∧ AuxNs6441 s.H s.μ c ∧
    E * aux_decl_38 θ = c * E ∧ ∀ z, ad s.H.L ℂ (E *ᵥ fun i => t i) *ᵥ z = 0 ↔ (c - 1) *ᵥ z = 0 := by
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := T.2.2 1 one_pos
  rw [pow_one] at aux_sym_5336 aux_sym_5555
  have o : Fin D.n → ∃ a ≠ 0, ad D.L ℚ (aux_sym_7755 t) *ᵥ a = 0 := fun i => (eq_or_ne (aux_sym_7755 t) 0).elim
    (fun e => ⟨Pi.single i 1, by simp, by rw [e, aux_eq_zero_lem_1359, zero_mulVec]⟩) fun e => ⟨_, e, aux_sym_6513 _⟩
  have e1 := @aux_sym_7358 _ _ _ T.2.1 0 1 (fun a => by simpa using (aux_sym_5555 a).2) (by simpa using o)
  have e2 := @aux_sym_7358 _ _ _ aux_sym_5336 1 0 (fun a => by simpa using (aux_sym_5555 a).1) (by simpa [aux_sym_5555] using o)
  have f : aux_sym_79 θ y = y := by
    simpa [aux_sym_79] using e1 (E := 1) (a := y) (fun a => (one_mulVec _).trans (congrArg _ (one_mulVec a).symm)) (by
      rw [aux_eq_lem_10312, neg_eq_zero, show aux_sym_8218 (aux_sym_7755 t) = fun i => (t i : ℝ) from funext fun i => Rat.cast_intCast _, ← aux_decl_282] at h
      simpa using h)
  have f' : aux_sym_79 θ⁻¹ y = y := by rw [← f, ← aux_lem_12298, aux_eq_lem_14076 T.1, aux_lem_7875, f]
  obtain ⟨c, c1, c2, aux_sym_10146⟩ := aux_eq_lem_7591 p (f' ▸ aux_lem_31210 (E' := E * aux_decl_38 θ) p (aux_lem_33225 T.1) (by
    rw [Matrix.mul_assoc, ← aux_sym_6671.aux_sym_4504.K.aux_eq_lem_12289, aux_eq_lem_8832 T.1, aux_sym_6671.aux_sym_4504.K.aux_eq_lem_8533, Matrix.mul_one]))
  obtain ⟨S, u⟩ := (aux_sym_1498.1 p).2.1
  refine ⟨f, c, c1, c2, aux_sym_10146, fun z => ?_⟩
  rw [← u.aux_sym_4847 z, sub_mulVec, sub_eq_zero, one_mulVec]
  have aux_sym_10046 : ∀ a, E *ᵥ aux_decl_38 θ *ᵥ a = c *ᵥ E *ᵥ a := fun a =>
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a) aux_sym_10146).trans (mulVec_mulVec _ _ _).symm)
  exact ⟨fun b => (aux_sym_10046 _).symm.trans ((e1 (fun a => aux_decl_282 ℂ t ▸ u.aux_sym_10896 _ a) (b.trans (by simp))).trans (by simp)), fun b =>
    (u.aux_sym_10896 _ _).symm.trans (aux_decl_282 ℂ t ▸ (e2 aux_sym_10046 (b.trans (by simp))).trans (by simp))⟩
theorem aux_sym_5023 (A : matrixDef_109 s U t y Λ (q * E)) (u : AuxNs120 s.H.L q) : z ∈ E.mulVec '' aux_sym_4045 D U t y ↔ q *ᵥ z ∈ aux_sym_8722 s Λ := by
  rw [← A.2.2]
  exact exists_congr fun b => and_congr_right fun _ => by rw [← mulVec_mulVec, (mulVec_injective_of_isUnit u.1).eq_iff]
theorem aux_sym_8241 (gt : complexDef_303) (A : matrixDef_109 s U t y Λ (q * E)) (u : AuxNs120 s.H.L q) : z ∈ E.mulVec '' aux_sym_4045 D U t y ↔
    ad s.H.L ℂ (E *ᵥ fun i => t i) *ᵥ z = 0 ∧ aux_sym_6854 s Λ (q *ᵥ z) := by
  rw [aux_sym_5023 A u, gt D s U t y Λ _ A, ← mulVec_mulVec, ← aux_sym_10576.aux_sym_1028 u.2, (mulVec_injective_of_isUnit u.1).eq_iff' (mulVec_zero q)]
theorem aux_lem_900 (h : g.aux_sym_7508 ξ y E) : AuxNs30 s E 0 y := ⟨(g.fr _ _ _ h).1, by rw [neg_zero, aux_sym_8114, Matrix.one_mul]; exact (g.fr _ _ _ h).2.1⟩
theorem aux_sym_5404 (C : D.AuxNs171) : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 three_pos dvd_rfl).1
theorem aux_ne_zero_lem_481 (h : g.aux_sym_7508 ξ y E) : C.θ 3 y g.i ≠ 0 ∧ ∀ j, ξ (g.f j) = C.θ 3 y j / C.θ 3 y g.i :=
  have k := g.fr _ _ _ h
  have n : C.θ 3 y g.i ≠ 0 := fun e => (aux_sym_5404 C).model.ne y k.1 (funext fun j => by rw [← k.2.2.1 j, e, mul_zero]; rfl)
  ⟨n, fun j => eq_div_of_mul_eq n (k.2.2.1 j)⟩
theorem aux_decl_274 (h : AuxNs120 s.H.L q) : auxDef_3608 s.H ⊤ q := ⟨h, fun _ _ _ => trivial⟩

end aux_sym_6671.aux_sym_5162.AuxNs4929
