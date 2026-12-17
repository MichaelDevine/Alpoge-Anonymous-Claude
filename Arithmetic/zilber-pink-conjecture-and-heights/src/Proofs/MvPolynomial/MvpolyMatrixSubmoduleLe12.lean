import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix55
import Proofs.MvPolynomial.MvpolyPolySubmoduleEqZero5
import Proofs.Complex.ComplexIUnion
import Proofs.Complex.ComplexSubset2
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq42

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_604
open aux_sym_9078 Matrix MvPolynomial AuxNs893
open aux_sym_3620 (aux_sym_6058 E AuxNs6792 AuxNs781 Le aux_sym_302 aux_sym_10407 aux_le_lem_6896 aux_le_lem_9176 aux_eq_lem_9873)
open aux_sym_9078.aux_sym_3096 (aux_sym_4958)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

variable {M : ℕ}
theorem aux_le_lem_1857 (l : aux_sym_3875) (𝔥 : Lie (g + r)) : aux_decl_215 g ⊥ ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, h, rfl⟩
  rw [(Submodule.mem_bot ℚ).1 h]; simp)
theorem aux_le_lem_2222 (l : aux_sym_3875) (L : aux_sym_8736 g M) {𝔥 : Lie (g + r)} {T} (a : aux_sym_7570 𝔥 T) {W} (h : W ⊆ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T)) :
    aux_sym_3724 M W + aux_sym_3558 M W ≤ aux_sym_5355 𝔥 T := by
  have := Nat.sInf_le (s := {n | ∃ S, AuxNs576 M S ∧ W ⊆ S ∧ aux_sym_3558 M S = n}) ⟨_, ⟨𝔥, T, a, aux_le_lem_1857 l 𝔥, rfl⟩, h, (L.aux_sym_6591 r 𝔥 T a).2.1⟩
  simp only [F.aux_sym_3781, sub_add_cancel]
  exact_mod_cast this
theorem aux_lem_26632 (G : AuxStruct184) (l : aux_sym_3875) (L : aux_sym_8736 g M) {W : Set (aux_sym_3628 (g + r))} (s : W ⊆ aux_sym_10858 g r) {x} (h : x ∈ W) :
    (sd x : ℤ) ≤ aux_sym_3724 M W + aux_sym_3558 M W := by
  obtain ⟨𝔭, -, hp⟩ := (l.fld_1691 g r).2.1
  obtain ⟨_, ⟨𝔥, T, a, -, rfl⟩, u, e⟩ := Nat.sInf_mem (s := {n | ∃ S, AuxNs576 M S ∧ W ⊆ S ∧ aux_sym_3558 M S = n})
    ⟨_, _, ⟨𝔭, x, (hp x (s h)).1, aux_le_lem_1857 l 𝔭, rfl⟩, fun y hy => aux_mem_lem_2483 _ ((hp x (s h)).2.1.ge (s hy)), rfl⟩
  obtain ⟨γ, hγ, y, hy, rfl⟩ := u h
  obtain ⟨𝔨, c⟩ := aux_exists_lem_379 G γ 𝔥
  obtain ⟨-, t1, -, t2⟩ := (aux_lem_4573 G l (aux_sym_9218 l hγ) c).2.2 y hy.1
  have m := aux_le_lem_2017 ((t1 (a.aux_lem_26489.1 hy)).aux_le_lem_7911 l) (aux_sym_47 γ.1 y)
  rw [t2, a.aux_eq_lem_13396 l (a.aux_lem_26489.1 hy), ← (L.aux_sym_6591 r 𝔥 T a).2.1, e] at m
  simp only [F.aux_sym_3781, sub_add_cancel]
  exact_mod_cast m
theorem aux_sym_2944 (l : aux_sym_3875) (L : aux_sym_8736 g M) {𝔩 : Lie (g + r)} {τ₀ q} (n : aux_sym_5787 𝔩 τ₀) {V} (h : V ⊆ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔩 τ₀))
    (hq : q ∈ aux_sym_179 𝔩 τ₀) : aux_sym_3724 M V + aux_sym_3558 M V + aux_sym_5355 (𝔩 ⊓ aux_decl_364 q) q ≤ aux_sym_5355 𝔩 τ₀ + sd q := by
  obtain ⟨x1, aux_sym_9368, aux_sym_9616⟩ := (l.fld_256 g r 𝔩 τ₀ n).2.1 q hq
  have a := ((l.fld_1691 g r).2.2 q hq.1).1
  obtain ⟨s1, s2⟩ := ((l.fld_256 g r 𝔩 q x1).2.2.2.1 _ (a.aux_sym_9307 l)).2.2.2.2 ((((l.fld_1691 g r).2.2 q hq.1).2.2.2.1 𝔩 x1.2.1).1 x1)
  have := aux_le_lem_2222 l L (a.up le_sup_right s1.2.1) (h.trans (aux_subset_lem_64 _ (aux_sym_9368.ge.trans (aux_subset_lem_45 le_sup_left q))))
  unfold sd
  omega
theorem aux_le_lem_5660 (k : aux_sym_6675) {w Z : ℕ} {x : aux_sym_3628 (g + r)} (h : x ∈ aux_sym_7681 g r M w Z) (x0 : co M x ≠ 0) : aux_sym_332 F.aux_sym_4014 (co M x) ≤ w := by
  obtain ⟨c₀, h₀⟩ := Function.ne_iff.1 x0
  by_contra hn
  obtain ⟨j, hj⟩ := ((k.hRK _ _ F.aux_sym_4014 _ _ x0 x0).1 c₀ h₀ (w + 1)).1 (by omega)
  obtain ⟨f, aux_sym_1305, -, ⟨e, f1⟩, f2⟩ := h.2 (Fin.cons c₀ j)
  refine aux_sym_1305 (map_injective (algebraMap ℤ F.aux_sym_4014) (algebraMap ℤ F.aux_sym_4014).injective_int
    ((AuxNs893.A.aux_sym_8476 hj (f1.map _) ?_).trans (map_zero _).symm))
  have : (Fin.cons 1 fun i => co M x (j i) / co M x c₀ : Fin (w + 1 + 1) → ℂ) = (co M x c₀)⁻¹ • (co M x ∘ Fin.cons c₀ j) :=
    funext fun i => Fin.cases (inv_mul_cancel₀ h₀).symm (fun i => div_eq_inv_mul _ _) i
  rw [aeval_map_algebraMap, this, ← aux_lem_6541, aux_lem_5346 (f1.map _), aux_lem_6541, f2, mul_zero]
theorem aux_sym_325 (G : AuxStruct184) (k : aux_sym_6675) (b : aux_sym_10213) (L : aux_sym_8736 g M) {w Z : ℕ} (K : Subfield ℂ) [IsAlgClosed K]
    (c : F.aux_sym_223 (aux_sym_10858 g r) (F.mvpolyComplexCoeffDef_14 (co M) F.aux_sym_4014) (aux_sym_7681 g r M w Z)) {x} (h : x ∈ aux_sym_7681 g r M w Z) :
    ∃ W, aux_sym_4123 M (aux_sym_7681 g r M w Z) W ∧ x ∈ W ∧ aux_sym_3724 M W + aux_sym_3558 M W + aux_sym_332 K (co M x) ≤ sd x + w := by
  obtain ⟨⟨𝒯, aux_sym_1403⟩, -⟩ := b.aux_sym_4840 g r M _ _ L.good
  have no := (G.f.fld_1818 _ _ _ _ _ aux_sym_1403).1
  obtain ⟨g1, g2, aux_sym_8244⟩ := L.gen r K inferInstance x h.1
  have aux_sym_10718 := aux_sym_8244 (aux_decl_322 M K x) (mem_of_complex_lem_189 _ _ h.1) subset_rfl
  obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_le_lem_1181 (aux_sym_1043 := AuxNs576 M) (⟨Nat.sSup_mem ⟨0, aux_sym_2832.K.ComplexNs2.aux_subset_lem_38 (aux_sym_2832.aux_sym_220.aux_sym_840 g1.1)
    (aux_sym_2832.K.ComplexNs2.aux_lem_403 g1)⟩ no.bdd, fun _ => le_csSup no.bdd⟩ : IsGreatest (F.aux_decl_20 (aux_sym_10858 g r) (F.aux_sym_4243 (co M)) (aux_sym_10858 g r)) _)
    g1 (aux_lem_18486 (of_complex_lem_416 (le_of_complex_lem_46 K) c) h)
  have aux_sym_4648 : aux_sym_3724 M W ≤ aux_sym_3724 M (aux_decl_322 M K x) := aux_sym_9490
  obtain ⟨y, aux_sym_2778, y2⟩ := (G.f.fld_1557 _ _ _ _ _ aux_sym_1403).1 W F.aux_sym_4014 aux_sym_3055.1 (Algebraic.countable ℚ ℂ |>.mono fun _ h => mem_algebraicClosure_iff.1 h)
  have h_step_28263 : aux_sym_3558 M W ≤ aux_sym_3558 M (aux_decl_322 M F.aux_sym_4014 y) := (G.f.fld_1254 _ _ _ no).2.2.2.1 _ _ y2
  have aux_sym_9215 := (L.gen r F.aux_sym_4014 inferInstance y (aux_sym_3055.2.1 aux_sym_2778).1).2.1
  have h_step_20990 := aux_le_lem_5660 k (aux_sym_3055.2.1 aux_sym_2778) (aux_sym_1403.ne _ (aux_sym_3055.2.1 aux_sym_2778).1)
  exact ⟨W, aux_sym_3055, aux_sym_2416 (mem_of_complex_lem_189 _ _ h.1), by omega⟩
def aux_sym_7584 {m v : ℕ} (y : Fin m × Fin v → ℂ) (u : Fin v → ℂ) (x : Fin (m + 1) × Fin v) : ℂ :=
  Fin.lastCases (u x.2) (fun i => y (i, x.2)) x.1
theorem of_complex_lem_207 {m v D : ℕ} {Φ : (Fin (m + 1) × Fin v → ℂ) → ℂ} (h : AuxNs217 D Φ) :
    (∀ u, AuxNs217 D fun y => Φ (aux_sym_7584 y u)) ∧ ∀ y, AuxNs217 D fun u => Φ (aux_sym_7584 y u) := by
  refine ⟨fun u => ?_, fun y => ?_⟩
  · convert h.aux_sym_60 fun x => Fin.lastCases (.inl (u x.2)) (fun i => .inr (i, x.2)) x.1 using 3
    ext ⟨i, x⟩
    induction i using Fin.lastCases <;> simp [aux_sym_7584]
  · convert h.aux_sym_60 fun x => Fin.lastCases (.inr x.2) (fun i => .inl (y (i, x.2))) x.1 using 3
    ext ⟨i, x⟩
    induction i using Fin.lastCases <;> simp [aux_sym_7584]
theorem eq_of_complex_lem_153 {m v : ℕ} (y : Fin (m + 1) × Fin v → ℂ) : aux_sym_7584 (fun x => y (x.1.castSucc, x.2)) (fun i => y (Fin.last m, i)) = y := by
  ext ⟨i, x⟩
  induction i using Fin.lastCases <;> simp [aux_sym_7584]
theorem AuxNs217.mono {σ : Type} {d d' : ℕ} {f : (σ → ℂ) → ℂ} (h : AuxNs217 d f) (l : d ≤ d') : AuxNs217 d' f :=
  let ⟨P, a, b⟩ := h; ⟨P, a.trans l, b⟩
theorem AuxNs5032.mono {R R' : ℕ} (h : AuxNs5032 g r M R) (l : R ≤ R') : AuxNs5032 g r M R' := fun c =>
  let ⟨𝓔, a, b⟩ := h c
  ⟨𝓔, fun f x => ⟨(a f x).1.mono l (pow_le_pow_right₀ one_le_two l), (a f x).2⟩, b⟩

theorem aux_sym_4 {R μ j v n e M : ℕ} (b : aux_sym_3620.aux_sym_6058 R) (h1 : μ ≤ R) (h2 : j ≤ R) (h3 : v ≤ R) (h4 : n ≤ R) (h5 : e ≤ R) (aux_sym_10106 : M ≤ R) :
    8 * M ^ 2 ≤ E 1 R ∧ μ + j * v + 2 + j * n ≤ E 1 R ∧ (e + 1) ^ (v + 1) ≤ E 1 R ∧ 1 + (v + 1) * e ≤ E 1 R ∧ 1 + j ≤ E 1 R :=
  ⟨aux_sym_10407 b (Le.mul Le.aux_sym_373 (Le.pow (Le.aux_decl_256 aux_sym_10106) Le.aux_sym_373)), aux_sym_10407 b (Le.add (Le.add (Le.add (Le.aux_decl_256 h1)
    (Le.mul (Le.aux_decl_256 h2) (Le.aux_decl_256 h3))) Le.aux_sym_373) (Le.mul (Le.aux_decl_256 h2) (Le.aux_decl_256 h4))),
    aux_sym_10407 b (Le.pow (Le.add (Le.aux_decl_256 h5) Le.aux_sym_373) (Le.add (Le.aux_decl_256 h3) Le.aux_sym_373)),
    aux_sym_10407 b (Le.add Le.aux_sym_373 (Le.mul (Le.add (Le.aux_decl_256 h3) Le.aux_sym_373) (Le.aux_decl_256 h5))), aux_sym_10407 b (Le.add Le.aux_sym_373 (Le.aux_decl_256 h2))⟩
theorem aux_sym_6050 {R n : ℕ} (b : aux_sym_3620.aux_sym_6058 R) (h : n ≤ R) : (R + 2) ^ AuxNs893.A.aux_sym_2730 n ≤ E 1 R ∧ R + 1 ≤ E 1 R ∧ (R + 1) ^ n ≤ E 1 R :=
  ⟨aux_sym_10407 b (Le.pow (Le.add (Le.aux_decl_256 le_rfl) Le.aux_sym_373) (Le.mul (Le.pow Le.aux_sym_373 (Le.mul (Le.add (Le.aux_decl_256 h) Le.aux_sym_373)
    (Le.add (Le.aux_decl_256 h) Le.aux_sym_373))) (Le.pow (Le.add (Le.aux_decl_256 h) Le.aux_sym_373) Le.aux_sym_373))), aux_sym_10407 b (Le.add (Le.aux_decl_256 le_rfl) Le.aux_sym_373),
    aux_sym_10407 b (Le.pow (Le.add (Le.aux_decl_256 le_rfl) Le.aux_sym_373) (Le.aux_decl_256 h))⟩
theorem aux_sym_10119 {R j v n : ℕ} (b : aux_sym_3620.aux_sym_6058 R) (h2 : j ≤ R) (h3 : v ≤ R) (h4 : n ≤ R) :
    R * R + R * R + j * v ≤ E 1 R ∧ j * n + 1 ≤ E 1 R ∧ (j + 1) * R ≤ E 1 R :=
  ⟨aux_sym_10407 b (Le.add (Le.add (Le.mul (Le.aux_decl_256 le_rfl) (Le.aux_decl_256 le_rfl)) (Le.mul (Le.aux_decl_256 le_rfl) (Le.aux_decl_256 le_rfl)))
    (Le.mul (Le.aux_decl_256 h2) (Le.aux_decl_256 h3))), aux_sym_10407 b (Le.add (Le.mul (Le.aux_decl_256 h2) (Le.aux_decl_256 h4)) Le.aux_sym_373),
    aux_sym_10407 b (Le.mul (Le.add (Le.aux_decl_256 h2) Le.aux_sym_373) (Le.aux_decl_256 le_rfl))⟩
theorem aux_sym_4206 {Z R c n e : ℕ} (b : aux_sym_3620.aux_sym_6058 Z) (h1 : R ≤ Z) (h2 : c ≤ Z) (h3 : n ≤ Z) (h4 : e ≤ Z) :
    2 * (n * e + c * ((2 ^ Z + 2 ^ Z + 1) ^ (Z + 1) ^ R * Z)) + 1 ≤ E 1 Z :=
  aux_sym_10407 b (Le.add (Le.mul Le.aux_sym_373 (Le.add (Le.mul (Le.aux_decl_256 h3) (Le.aux_decl_256 h4)) (Le.mul (Le.aux_decl_256 h2) (Le.mul (Le.pow
    (Le.add (Le.add (Le.pow Le.aux_sym_373 (Le.aux_decl_256 le_rfl)) (Le.pow Le.aux_sym_373 (Le.aux_decl_256 le_rfl))) Le.aux_sym_373)
    (Le.pow (Le.add (Le.aux_decl_256 le_rfl) Le.aux_sym_373) (Le.aux_decl_256 h1))) (Le.aux_decl_256 le_rfl))))) Le.aux_sym_373)
end aux_sym_2832.aux_sym_604
