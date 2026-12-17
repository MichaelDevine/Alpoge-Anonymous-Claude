import Proofs.Complex.ComplexCardSumEq
import Proofs.Polynomial.PolyMatrixFinrankEq4
import Proofs.Matrix.MatrixFinrankComplex5

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.T
open Matrix aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6279 aux_sym_6671.aux_sym_2902.AuxNs2056 AuxNs6218 AuxNs5875 AuxNs5875.AuxNs2714
open aux_sym_4729 (aux_sym_6058 A AuxStruct114 aux_sym_1701 aux_sym_2788 AuxNs4330 aux_sym_3340)
open aux_sym_4729.AuxNs924 (aux_sym_8505 aux_lem_17504 aux_sym_738)
open aux_sym_4729.K (aux_sym_4813 aux_sym_10768 aux_le_lem_3231)
open aux_sym_9078 (AuxNs196)
open aux_sym_2832 (aux_sym_2836)
variable {g r Z Y : ℕ} {F : ℕ → ℕ}

theorem aux_lem_30134 {D : AuxStruct54} (h : aux_sym_2788 D Z) (l : Z ≤ Y) : aux_sym_2788 D Y :=
  ⟨le_trans h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, fun i => aux_sym_8505 (h.2.2 i) l⟩
theorem aux_lem_4814 {B : AuxNs6218 g} (h : aux_sym_8460 B Z) (l : Z ≤ Y) : aux_sym_8460 B Y :=
  ⟨aux_lem_30134 h.1 l, aux_lem_30134 h.2.1 l, aux_lem_30134 h.2.2.1 l, fun i j k => aux_sym_8505 (h.2.2.2 i j k) l⟩
theorem aux_iff_lem_1796 {n n' m : ℕ} {e : Fin n ⊕ Fin n' ≃ Fin m} {α : Type} {x x'} (Q : α → Prop) :
    (∀ i, Q (aux_sym_5035 e x x' i)) ↔ (∀ i, Q (x i)) ∧ ∀ i, Q (x' i) := e.surjective.forall.trans (Sum.forall.trans (by simp [aux_eq_lem_15578]))
theorem complex_sum_eq_lem_45 {n : ℕ} (b : Fin n → AuxNs196 g ℤ) (a : aux_sym_3583 n ℂ) (p q) : aux_sym_74 ℂ b a p q = ∑ i, a i * b i p q := by
  simp [aux_eq_lem_14167, Matrix.sum_apply]
theorem complex_lem_234 {B : AuxNs6218 g} {b} (e : B.ρ = aux_sym_74 ℚ b) (h : aux_sym_8460 B Z) (i p q) : aux_sym_1701 Z (b i p q : ℂ) := by
  have := aux_sym_4729.K.P.aux_sym_2284 (Rat.castHom ℂ) (h.2.2.2 i p q)
  rw [e, aux_eq_lem_14652] at this
  exact Rat.cast_intCast (α := ℂ) (b i p q) ▸ this
theorem aux_sym_3763 {D E : AuxStruct54} (ε : Fin D.n → Fin E.n) (z : aux_sym_6058 Z) (h : ∀ y ∈ E.X, (fun a => y (ε a)) ∈ D.X)
    (aux_sym_1028 : ∀ x y : aux_sym_3583 E.n ℚ, (fun a => (ad E.L ℚ x *ᵥ y) (ε a)) = ad D.L ℚ (fun a => x (ε a)) *ᵥ fun a => y (ε a)) :
    ∃ α, AuxNs4330 Z α ∧ aux_sym_3340 E D α 0 ∧ ∀ y, aux_sym_4062 α *ᵥ y + 0 = fun a => y (ε a) := by
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin D.n) (Fin E.n) ℚ, ∀ a k, α a k = if ε a = k then 1 else 0 := ⟨of fun a k => _, fun _ _ => rfl⟩
  have k : ∀ y, α *ᵥ y = fun a => y (ε a) := fun y => funext fun a => by simp [e, mulVec, dotProduct]
  have k' : ∀ y, aux_sym_4062 α *ᵥ y + 0 = fun a => y (ε a) := fun y => funext fun a => by
    simp [e, aux_sym_4062, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  have o : 1 ≤ Z := le_trans (by decide) z
  refine ⟨α, fun a j => ?_, ⟨fun x => ext_iff_mulVec.2 fun y => ?_, ⟨by simp [ad], ?_⟩, fun y u => k' y ▸ h y u⟩, k'⟩
  · rw [e]
    split_ifs
    exacts [Int.cast_one (R := ℚ) ▸ aux_lem_17504 (by simpa using o) o, aux_sym_738 o]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, k, aux_sym_1028]
  · refine Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_
    rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨(aux_sym_122.aux_lem_18342 (mem_connectedComponentIn D.mem)).2.1, zero_mem _⟩ : D.aux_decl_364 0 ≤ ⊥) u), mulVec_zero]

variable {B B' : AuxNs6218 g} {B₂ : AuxNs6218 (g + g)} {E₂ : AuxStruct54} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n}
  {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n} {b : Fin B.aux_sym_9779.n → AuxNs196 g ℤ} {b' : Fin B'.aux_sym_9779.n → AuxNs196 g ℤ} {b₂ : Fin B₂.aux_sym_9779.n → AuxNs196 (g + g) ℤ}
  {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ}
theorem aux_sym_8736.small (h : aux_sym_8736 e e₂ b b' b₂ Λ) (ρ : B.ρ = aux_sym_74 ℚ b) (ρ' : B'.ρ = aux_sym_74 ℚ b') (ρ₂ : B₂.ρ = aux_sym_74 ℚ b₂) (s : aux_sym_8460 B Z) (s' : aux_sym_8460 B' Z)
    (s₂ : aux_sym_8460 B₂ Z) (i k) : |Λ i k| ≤ A 5 Z := by
  have z := s.1.1
  have o : 1 ≤ Z := le_trans (by decide) z
  have l := fun j => AuxNs5875.aux_le_lem_6523 (Nat.zero_le j) Z
  obtain ⟨a, d, a', d', w⟩ := aux_sym_1139 (e₂ := e₂) (Pi.single k (1 : ℂ))
  have q : ∀ j, aux_sym_1701 Z (Pi.single (M := fun _ => ℂ) k 1 j) := fun j => by
    rw [Pi.single_apply]
    split_ifs
    exacts [Int.cast_one (R := ℂ) ▸ aux_lem_17504 (by simpa using o) o, aux_sym_738 o]
  rw [w, aux_iff_lem_1796, aux_iff_lem_1796, aux_iff_lem_1796] at q
  obtain ⟨t, u, v⟩ := h.ex ℂ a d a' d'
  have : ∀ j, aux_sym_1701 (A 5 Z) (aux_sym_5035 B₂.e t (aux_sym_5035 e d d') j) := (aux_iff_lem_1796 _).2 ⟨fun j => aux_eq_lem_9196 4 1 Z ▸ aux_sym_3958 ((aux_sym_10768 z).aux_sym_8675 1) (s₂.2.1.2.1.1.trans (l 1))
    (b := fun p : _ × _ => fun i => b₂ i p.1 p.2) (t := fun p => aux_sym_74 ℂ b₂ t p.1 p.2) (fun p i => aux_sym_8505 (complex_lem_234 ρ₂ s₂ _ _ _) (l 1)) (fun p => by
      rw [v, aux_eq_lem_6402, reindex_apply, submatrix_apply]
      generalize (aux_sym_2832.aux_sym_7858 g g).symm p.1 = p1
      generalize (aux_sym_2832.aux_sym_7858 g g).symm p.2 = p2
      rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2
      exacts [(complex_sum_eq_lem_45 b a p1 p2).symm.subst (aux_decl_262 z s.2.1.2.1.1 q.1.1 fun i => complex_lem_234 ρ s i _ _), aux_sym_738 (o.trans (l 1)),
        aux_sym_738 (o.trans (l 1)), (complex_sum_eq_lem_45 b' a' p1 p2).symm.subst (aux_decl_262 z s'.2.1.2.1.1 q.2.1 fun i => complex_lem_234 ρ' s' i _ _)])
    (fun x => ⟨fun c => h.m₂.aux_sym_9417 (Matrix.ext fun p p' => (complex_sum_eq_lem_45 _ _ _ _).trans (c (p, p'))), fun c p => c ▸ (complex_sum_eq_lem_45 _ _ _ _).symm⟩) j,
    (aux_iff_lem_1796 _).2 ⟨fun j => aux_sym_8505 (q.1.2 j) (l 5), fun j => aux_sym_8505 (q.2.2 j) (l 5)⟩⟩
  rw [← u, ← w] at this
  simpa using ((aux_sym_4729.K.AuxNs366.aux_sym_1298 _ _ (this i)).2.2.2.2.2.2 (Λ i k) (by simp)).2
theorem aux_sym_8736.aux_le_lem_3274 (h : aux_sym_8736 e e₂ b b' b₂ Λ) (a₀ : AuxStruct182) (x : AuxStruct44) (aux_sym_10448 : aux_sym_4729.AuxNs4685.auxDef_5249) (aux_sym_8744 : AuxStruct114 F) (aux_sym_3555 : aux_sym_4729.auxDef_12687 F) (s₂ : aux_sym_2788 E₂ Z)
    (s : aux_sym_2788 B₂.E Z) (hA : ∀ i j, |Λ i j| ≤ A 5 Z) {U N y} (o : E₂.aux_sym_5787 U y) (d : E₂.AuxNs313 U N) (n : N ≤ Z) :
    ∃ N' ≤ F^[5] Z, B₂.E.AuxNs313 (U.map (Λ.map Int.cast).mulVecLin) N' := by
  obtain ⟨a, la, ha⟩ := aux_sym_10448 B₂.E Z s.1 ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩
  obtain ⟨γ, hγ, q⟩ := (aux_sym_3555 E₂ Z s₂).1 y o.1
  have t := (((x.lv E₂ 3).1 γ).1 hγ).1
  have o' := (aux_sym_122.aux_sym_79 x.lv x.aux_sym_6849 t o).1
  obtain ⟨v, aux_sym_6589⟩ := ((x.aux_sym_10256 E₂ _ _ o').2.1 N).1 (aux_sym_122.aux_lem_17073 t d)
  have sp : AuxNs4273 _ (F (F Z) * N ^ 2) := aux_sym_463.aux_sym_5684 aux_sym_6589 o' fun i => Submodule.subset_span ⟨(aux_sym_6589.2 _).1, _, rfl, fun j => by
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact_mod_cast (aux_sym_3555 E₂ _ (aux_lem_30134 s₂ (aux_lt_lem_777 aux_sym_8744 Z).le)).2.1 _ _ N v q o' aux_sym_6589 j i⟩
  obtain ⟨N', nb, aux_sym_9054⟩ := (ha _ (E₂.n * (A 5 Z * (F (F Z) * N ^ 2))) (Submodule.map_le_iff_le_comap.2 (aux_sym_5562.aux_sym_294 sp fun w u v =>
    Submodule.subset_span ⟨⟨_, u, rfl⟩, Λ *ᵥ w, (aux_sym_122.aux_eq_lem_11509 _ _).symm, fun i => aux_sym_5562.aux_sym_2926 (hA i) v⟩))).1 _
    (h.aux_sym_8738.aux_sym_9307 (fun w => by rw [eq_of_matrix_lem_420, h.aux_sym_1028]) (h.aux_sym_9606 a₀.l o'.1) o')
  obtain ⟨η, i, j⟩ := h.aux_decl_416 a₀.G.f.fld_267 a₀.G.f.fld_1768 x.lv (inv_mem hγ)
  refine ⟨N', nb.trans ?_, ?_⟩
  · have l : Z ≤ F^[4] Z := aux_le_lem_8743 aux_sym_8744 (Nat.zero_le 4) Z
    have z : aux_sym_6058 (F^[4] Z) := le_trans s.1 l
    have c := fun j (u : j ≤ 9 * 4) => (AuxNs5875.aux_le_lem_6523 u Z).trans (aux_le_lem_3118 aux_sym_8744 4 Z)
    have : aux_sym_4729.K.aux_sym_2733 (aux_sym_4813 z) E₂.n 0 := ⟨s₂.2.1.1.trans l⟩
    have : aux_sym_4729.K.aux_sym_2733 (aux_sym_4813 z) N 0 := ⟨n.trans l⟩
    have : aux_sym_4729.K.aux_sym_2733 (aux_sym_4813 z) a 0 := ⟨la.trans (c 30 (by omega))⟩
    have : aux_sym_4729.K.aux_sym_2733 (aux_sym_4813 z) (A 5 Z) 0 := ⟨c 5 (by omega)⟩
    have : aux_sym_4729.K.aux_sym_2733 (aux_sym_4813 z) (F (F Z)) 0 := ⟨aux_le_lem_8743 aux_sym_8744 (m := 2) (by omega) Z⟩
    exact (aux_le_lem_3231 z _).trans (((AuxNs5875.aux_le_lem_6523 (by omega) _).trans (aux_sym_8744.le _)).trans (aux_le_lem_9924 aux_sym_8744 le_rfl))
  convert aux_sym_122.aux_lem_17073 i aux_sym_9054 using 1
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  refine congrArg (Submodule.map · _) (LinearMap.ext fun w => ?_)
  simp only [LinearMap.comp_apply, mulVecLin_apply, j]
  rw [mulVec_mulVec w (aux_sym_5088 γ⁻¹), show aux_sym_5088 γ⁻¹ * aux_sym_5088 γ = 1 from (aux_eq_lem_10532 γ).2, one_mulVec]
theorem aux_iff_lem_1767 (a : AuxStruct182) (x : AuxStruct44) (aux_sym_10448 : aux_sym_4729.AuxNs4685.auxDef_5249) (aux_sym_8744 : AuxStruct114 F) (aux_sym_3555 : aux_sym_4729.auxDef_12687 F) (p : auxDef_688 e) (p₂ : auxDef_688 e₂) (s : aux_sym_8460 B Z) (s' : aux_sym_8460 B' Z)
    (s₂ : aux_sym_8460 B₂ Z) (t : aux_sym_2788 E₂ Z) (G : aux_sym_5898 E₂.n) : ∃ U : aux_sym_5898 B₂.E.n, (∀ N ≤ Z, ∀ y, E₂.aux_sym_5787 G y → E₂.AuxNs313 G N → ∃ N' ≤ F^[5] Z, B₂.E.AuxNs313 U N') ∧
      ∀ 𝔥 (x : B.P r) (x' : B'.P r), aux_sym_7570 (B := B₂) (𝔥, U) (aux_sym_2836 x.1 x'.1, aux_sym_297 e x.2 x'.2) ↔ AuxNs21 B B' e₂ 𝔥 G x x' := by
  obtain ⟨b, ρ, m⟩ := eq_of_linear_map_lem_29 B.aux_sym_10830
  obtain ⟨b', ρ', m'⟩ := eq_of_linear_map_lem_29 B'.aux_sym_10830
  obtain ⟨b₂, ρ₂, m₂⟩ := eq_of_linear_map_lem_29 B₂.aux_sym_10830
  obtain ⟨Λ, h⟩ := aux_exists_lem_402 p p₂ m m' m₂
  refine ⟨_, fun N n y o d => h.aux_le_lem_3274 a x aux_sym_10448 aux_sym_8744 aux_sym_3555 t s₂.2.2.1 (h.small ρ ρ' ρ₂ s s' s₂) o d n, fun 𝔥 z z' => and_congr_right fun u => ?_⟩
  obtain ⟨m1, aux_sym_1112⟩ := (aux_sym_2832.LT.AuxNs4376.aux_iff_lem_1123 _ _).1 u.1
  refine and_congr ((aux_lem_4089 B₂ u.1).trans ((p.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (aux_lem_4089 B m1) (aux_lem_4089 B' aux_sym_1112))).symm))
    (and_congr h.aux_sym_8738.aux_sym_60 ?_)
  rw [h.aux_decl_311 a.l m1 aux_sym_1112, ← eq_of_matrix_lem_420]
  exact h.aux_sym_8738.aux_sym_208

end AuxNs1671.T
