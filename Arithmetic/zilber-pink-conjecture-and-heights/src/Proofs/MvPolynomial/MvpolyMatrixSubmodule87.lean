import Proofs.MvPolynomial.MvpolyMatrixFinrank20
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLt3
import Proofs.MvPolynomial.MvpolyMatrixFinrank39
import Proofs.MvPolynomial.MvpolyMatrixDet226
import Proofs.MvPolynomial.MvpolyMatrixFinrankLe7

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_3964
open Matrix Complex aux_sym_9078 Filter Topology Metric MvPolynomial aux_sym_2832.N
open AuxNs893 (auxDef_5027)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : Sub r}

abbrev aux_sym_2727 (n : ℕ) := (aux_sym_6975 n × aux_sym_6975 n) × aux_sym_6975 n × aux_sym_6975 n
def box (n Y : ℕ) : Finset (aux_sym_2727 n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-Y) Y
def aux_sym_94 (H : aux_sym_2727 (g + r) → ℤ) : Set (aux_sym_3628 (g + r)) := {T ∈ aux_sym_10858 g r | aux_sym_8744 T ∈ aux_sym_10990 fun x => (H x : ℂ)}
def auxDef_5228 (g r e : ℕ) : Prop := ∀ (𝔥 : Lie (g + r)) T N, auxDef_5027 T → aux_sym_7570 𝔥 T → aux_sym_1601 𝔥 N →
  ∃ h : aux_sym_6975 (g + r) × aux_sym_6975 (g + r) → AuxNs196 (g + r) ℤ, (∀ k i j, |h k i j| ≤ (N + 2) ^ e) ∧
    aux_sym_13 𝔥 = Submodule.span ℂ (Set.range fun k => toC (aux_sym_345 (h k)))
def mvpolyComplexDistDef_11 (g r M δ K : ℕ) : Prop := ∀ (L β : Type) (S : Finset (aux_sym_3628 (g + r))) (f : β → MvPolynomial (aux_sym_3063 g r M) ℂ)
  (Q : L → MvPolynomial (Empty ⊕ AuxNs119 (g + r)) ℂ), (∀ k, aux_sym_3620.AuxNs781 Set.univ δ (f k)) → (∀ l, (Q l).totalDegree ≤ δ) →
  (∀ p ∈ S, auxDef_5027 p ∧ (∀ k, eval (co M p) (f k) = 0) ∧ ∀ d l, eval (Sum.elim d (aux_sym_261 p)) (Q l) = 0) → K < S.card →
  ∃ p ∈ S, ∃ T : ℂ → aux_sym_3628 (g + r), complexDistDef_15 T ∧ T 0 = p ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ p) ∧
    ∀ t ∈ ball (0 : ℂ) 1, (∀ k, eval (co M (T t)) (f k) = 0) ∧ ∃ d, ∀ l, eval (Sum.elim d (aux_sym_261 (T t))) (Q l) = 0
theorem aux_decl_285 (G : AuxStruct184) (l : aux_sym_3875) (b : aux_sym_10213) : aux_sym_2832.B.aux_sym_190 :=
  ⟨G.f.fld_1768, G.f.fld_1605, G.f.fld_268, l.aux_sym_1008, l.fld_164, l.fld_558, l.aux_sym_8447, b.aux_sym_5275, b.hB1, b.fld_2458⟩

section
variable (D : AuxNs462 g r M 𝔲) {w δ : ℕ} (c₀ : Fin D.n) (j : Fin w → Fin D.n) (s : Fin w → ℂ) (Z : aux_sym_4509 g r M 𝔲)
def aux_sym_304 : Set (aux_sym_3628 (g + r)) := {T ∈ Z.AuxStruct4 ∩ Z.Z | D.θ T c₀ ≠ 0 ∧ F.aux_sym_138 D.θ c₀ T ∘ j = s}
variable (d1 : ∀ i, (D.α i).degree ≤ δ) (d2 : ∀ i, (Z.β' i).degree ≤ δ)
include d1 d2
theorem aux_lem_7476 : ∃ (β β' : Type) (_ : Finite β') (f : β → MvPolynomial (aux_sym_3063 g r M) ℂ) (u : β' → MvPolynomial (aux_sym_3063 g r M) ℂ),
    (∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) ∧ (∀ k, ∃ n, (u k).IsHomogeneous n) ∧ ∀ T ∈ aux_sym_10858 g r,
      ((∀ k, eval (co M T) (f k) = 0) ∧ ∀ k, eval (co M T) (u k) ≠ 0) ↔ T ∈ aux_sym_304 D c₀ j s Z := by
  refine ⟨_, _, inferInstance, Sum.elim (fun i => monomial (D.α (j i)) 1 - C (s i) * monomial (D.α c₀) 1)
    fun i => monomial (Z.β i) 1 - monomial (Z.β' i) 1, Sum.elim (fun _ : Unit => monomial (D.α c₀) 1)
    (Sum.elim (fun i => monomial (Z.β i) 1) fun i => monomial (Z.β' i) 1), ?_, ?_, fun T hT => ?_⟩
  · rintro (i | i)
    exacts [⟨_, d1 c₀, (isHomogeneous_monomial 1 (D.hom (j i) c₀).1).sub ((isHomogeneous_monomial 1 rfl).C_mul _)⟩,
      ⟨_, d2 i, (isHomogeneous_monomial 1 (Z.deg i)).sub (isHomogeneous_monomial 1 rfl)⟩]
  · rintro (i | i | i) <;> exact ⟨_, isHomogeneous_monomial 1 rfl⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, eval_C, aux_sym_2832.C.eval_eq_of_complex_lem_14, one_mul, sub_eq_zero]
  exact ⟨fun ⟨⟨a1, a2⟩, a3, aux_sym_6438, aux_sym_6135⟩ => ⟨⟨⟨hT, fun i => ⟨aux_sym_6438 i, aux_sym_6135 i⟩⟩, hT, funext a2⟩, a3 (),
      funext fun i => (div_eq_iff (a3 ())).2 (a1 i)⟩, fun ⟨⟨a1, a2⟩, a3, aux_sym_6438⟩ => ⟨⟨fun i => (div_eq_iff a3).1 (congrFun aux_sym_6438 i),
      congrFun a2.2⟩, fun _ => a3, fun i => (a1.2 i).1, fun i => (a1.2 i).2⟩⟩
theorem mvpoly_complex_iff_lem_18 (X : aux_sym_2832.B.aux_sym_190) (hM : 0 < M) (h2 : 2 ∣ M) {γ : aux_sym_5458 (g + r)} (h : AuxNs3229 γ) :
    ∃ (β β' : Type) (_ : Finite β') (f : β → MvPolynomial (aux_sym_3063 g r M) ℂ) (u : β' → MvPolynomial (aux_sym_3063 g r M) ℂ),
    (∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) ∧ ∀ T ∈ aux_sym_10858 g r,
      ((∀ k, eval (co M T) (f k) = 0) ∧ ∀ k, eval (co M T) (u k) ≠ 0) ↔ aux_sym_47 γ.1 T ∈ aux_sym_304 D c₀ j s Z := by
  obtain ⟨β, β', i, f, u, a1, a2, a3⟩ := aux_lem_7476 D c₀ j s Z d1 d2
  choose n n1 aux_sym_6544 using a1
  choose m aux_sym_1112 using a2
  choose f' aux_sym_8407 aux_sym_6691 using fun k => X.mvpoly_complex_iff_lem_5 hM h2 h (aux_sym_6544 k)
  choose u' _ aux_sym_5404 using fun k => X.mvpoly_complex_iff_lem_5 hM h2 h (aux_sym_1112 k)
  exact ⟨β, β', i, f', u', fun k => ⟨_, n1 k, aux_sym_8407 k⟩, fun T hT => (and_congr (forall_congr' fun k => aux_sym_6691 k T hT)
    (forall_congr' fun k => (aux_sym_5404 k T hT).not)).trans (a3 _ (X.aux_sym_9938 h hT))⟩
variable {D c₀ j s Z}
theorem aux_mem_lem_2643 {T T' : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_304 D c₀ j s Z) (h' : T' ∈ aux_sym_10858 g r) (p : aux_sym_5591 (co M T) (co M T')) :
    T' ∈ aux_sym_304 D c₀ j s Z := by
  obtain ⟨β, β', i, f, u, a1, a2, a3⟩ := aux_lem_7476 D c₀ j s Z d1 d2
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := (a3 T h.1.1.1).2 h
  refine (a3 T' h').1 ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨n, -, e⟩ := a1 k
    exact (aux_lem_28813 (θ := co M) (K := Set.univ) ⟨n, _, e, fun _ => trivial, rfl⟩ p).2 (aux_sym_8407 k)
  · obtain ⟨n, e⟩ := a2 k
    exact _root_.mt (aux_lem_28813 (θ := co M) (K := Set.univ) ⟨n, _, e, fun _ => trivial, rfl⟩ p).1 (aux_sym_6691 k)
theorem aux_lem_16471 (b : aux_sym_10213) {c : ℝ} {𝒯} (hg : aux_sym_8606 g M c 𝒯) {S : Set (aux_sym_3628 (g + r))}
    (hc : (F.aux_sym_138 D.θ c₀ '' {τ ∈ S | D.θ τ c₀ ≠ 0 ∧ F.aux_sym_138 D.θ c₀ τ ∘ j = s}).Countable) : (S ∩ aux_sym_304 D c₀ j s Z).Countable := by
  refine (hc.biUnion (t := fun x _ => {T ∈ aux_sym_304 D c₀ j s Z | F.aux_sym_138 D.θ c₀ T = x}) fun x _ => ?a).mono ?b
  case b => exact fun T h => Set.mem_iUnion₂.2 ⟨F.aux_sym_138 D.θ c₀ T, ⟨T, ⟨h.1, h.2.2⟩, rfl⟩, h.2, rfl⟩
  rcases Set.eq_empty_or_nonempty {T ∈ aux_sym_304 D c₀ j s Z | F.aux_sym_138 D.θ c₀ T = x} with e | ⟨T₁, a1, rfl⟩
  · rw [e]; exact Set.countable_empty
  have : Countable (AuxNs196 (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  refine ((Set.countable_univ (α := aux_sym_5458 (g + r))).image2 ((b.fld_1274 g r M c 𝒯 hg 𝔲 D).2 Z T₁ a1.1.1).2.1
    fun γ T => aux_sym_47 γ.1 T).mono fun T ⟨a2, e⟩ => ?_
  obtain ⟨γ, aux_sym_8407, T', aux_sym_6691, rfl⟩ := (D.sep T₁ a1.1.1.1 T a2.1.1.1).1 ⟨D.θ T c₀ / D.θ T₁ c₀, div_ne_zero a2.2.1 a1.2.1,
    funext fun k => ((div_eq_iff a2.2.1).1 (congrFun e k)).trans (by
      simp only [F.aux_sym_138, Pi.smul_apply, smul_eq_mul, AuxNs462.θ]; ring)⟩
  exact ⟨γ, trivial, T', ⟨aux_sym_6691, (aux_mem_lem_2643 d1 d2 a2 aux_sym_6691.1
    (aux_lem_7253 ((((b.aux_sym_9596 g r M c 𝒯 hg).mem _).1 aux_sym_8407).2 T' aux_sym_6691.1))).1.2⟩, rfl⟩
end

variable (G : AuxStruct184) (l : aux_sym_3875) (b : aux_sym_10213) (aux_sym_1009 : aux_sym_9078.N.aux_sym_7693) {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (hg : aux_sym_8606 g M c 𝒯)
  {e N : ℕ} (ms : auxDef_5228 g r e) {Γ : Finset (aux_sym_5458 (g + r))} (hΓ : ∀ γ, AuxNs3229 γ → ∃ γ' ∈ Γ, AuxNs3229 γ' ∧ γ'⁻¹ * γ ∈ aux_sym_5353 g r M)
  (D : AuxNs462 g r M 𝔲)
include G l b aux_sym_1009 hg ms hΓ
theorem aux_sym_2804 {S : Set (aux_sym_3628 (g + r))} (h : D.AuxStruct232 S N) {q : aux_sym_3628 (g + r)} (hq : q ∈ S) : ∃ δ ∈ Γ, ∃ H ∈ box (g + r) ((N + 2) ^ e), ∃ y,
    AuxNs3229 δ ∧ auxDef_5027 y ∧ y ∈ aux_sym_94 H ∧ AuxNs2290 Empty ((4 * ((g + r) * (g + r)) + 1) * 2) (aux_sym_10990 fun x => (H x : ℂ)) ∧
      aux_sym_5591 (co M q) (co M (aux_sym_47 δ⁻¹.1 y)) ∧ S = aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_47 δ⁻¹.1 '' aux_sym_94 H) := by
  have aux_sym_9404 := b.aux_sym_9596 g r M c 𝒯 hg
  obtain ⟨𝔥, T, a₀, z, rfl⟩ := h
  obtain ⟨ε, e1, x, hx, rfl⟩ := hq
  have a := a₀.aux_lem_26489.1 hx
  rw [← a₀.aux_eq_lem_15017 a]
  obtain ⟨γ, hγ, red⟩ := aux_sym_2832.aux_sym_6390.aux_lem_24070 G.f.fld_1768 l.aux_sym_1008 l.fld_164 l.fld_558 aux_sym_1009 a.1
  obtain ⟨h_step_36266, aux_sym_4629⟩ := aux_exists_lem_379 G γ 𝔥
  obtain ⟨t1, -, t⟩ := aux_lem_4573 G l hγ aux_sym_4629
  obtain ⟨δ, hδ, i, m⟩ := hΓ γ hγ
  have a' := (t x a.1).2.1 a
  obtain ⟨h, h1, h2⟩ := ms _ _ N red a' (t1 N z)
  have dt : aux_sym_10990 (fun x => (h x.1 x.2.1 x.2.2 : ℂ)) = aux_sym_13 h_step_36266 := (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans h2.symm
  have aux_sym_3558 : aux_sym_94 (fun x => h x.1 x.2.1 x.2.2) = aux_sym_47 γ.1 '' aux_sym_179 𝔥 x := by
    rw [(t x a.1).2.2.1, aux_sym_94, dt]
    exact Set.ext fun y => ⟨fun b => a'.aux_lem_26489.2 ⟨b.1, a'.2.1, b.2⟩, fun b => ⟨b.1, (a'.aux_lem_26489.1 b).2.2⟩⟩
  refine ⟨δ, hδ, fun x => h x.1 x.2.1 x.2.2, Fintype.mem_piFinset.2 fun x => Finset.mem_Icc.2 (abs_le.1 (by
    exact_mod_cast h1 x.1 x.2.1 x.2.2)), aux_sym_47 γ.1 x, i, red, aux_sym_3558.ge ⟨x, aux_mem_lem_1481 _ a.1, rfl⟩, dt ▸ aux_lem_24928 l _ a', ?_, ?_⟩
  · rw [← aux_sym_10662 G l hγ (aux_lem_7420 l i) a.1]
    exact aux_sym_2832.C.aux_lem_29024 (aux_lem_7253 (((aux_sym_9404.mem _).1 e1).2 x a.1)) (((aux_sym_9404.mem _).1 m).2 x a.1)
  · rw [aux_sym_3558, Set.image_image, Set.image_congr fun y (h : y ∈ aux_sym_179 𝔥 x) => (aux_sym_10662 G l hγ (aux_lem_7420 l i) h.1).symm]
    symm
    refine Set.Subset.antisymm (aux_sym_2832.C.aux_lem_19605 G l (fun _ h => h.1) ?_) (aux_sym_2832.C.aux_lem_19605 G l ?_ fun y hy =>
      ⟨_, inv_mem m, _, ⟨y, hy, rfl⟩, (aux_sym_3653 G l (aux_sym_9218 l m) hy.1).symm⟩) <;> rintro _ ⟨y, hy, rfl⟩
    exacts [⟨_, m, y, hy, rfl⟩, aux_sym_9938 G l (aux_sym_9218 l m) hy.1]

theorem card_le_lem_161 (N : ℕ) : {S | D.aux_sym_1043 S ∧ D.AuxStruct232 S N}.ncard ≤ Γ.card * (box (g + r) ((N + 2) ^ e)).card := by
  classical
  rw [← Finset.card_product]
  refine le_trans (Set.ncard_le_ncard (fun S h => ?_) (Finset.finite_toSet _)) ((Set.ncard_coe_finset _).trans_le
    (Finset.card_image_le (f := fun x => aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_47 x.1⁻¹.1 '' aux_sym_94 x.2))))
  obtain ⟨𝔥, T, a, -, e⟩ := id h.2
  obtain ⟨δ, a1, H, a2, -, -, -, -, -, -, a3⟩ := aux_sym_2804 G l b aux_sym_1009 hg ms hΓ D h.2 (e.ge (aux_mem_lem_2483 _ (aux_mem_lem_1481 _ a.1)))
  exact Finset.mem_image.2 ⟨(δ, H), Finset.mem_product.2 ⟨a1, a2⟩, a3.symm⟩

theorem card_le_of_complex_finset_lem_2 {δ K w : ℕ} (aux_sym_4293 : mvpolyComplexDistDef_11 g r M δ K) (d1 : ∀ i, (D.α i).degree ≤ δ) (d3 : (4 * ((g + r) * (g + r)) + 1) * 2 ≤ δ)
    {S : Set (aux_sym_3628 (g + r))} (cl : F.aux_sym_223 (aux_sym_10858 g r) D.aux_sym_4243 S) (h : D.AuxStruct232 S N) (c₀ : Fin D.n) (j : Fin w → Fin D.n)
    (s : Fin w → ℂ) (hc : (F.aux_sym_138 D.θ c₀ '' {τ ∈ S | D.θ τ c₀ ≠ 0 ∧ F.aux_sym_138 D.θ c₀ τ ∘ j = s}).Countable)
    (Q : Finset (aux_sym_3628 (g + r))) (h1 : ∀ p ∈ Q, p ∈ S ∧ D.θ p c₀ ≠ 0 ∧ F.aux_sym_138 D.θ c₀ p ∘ j = s)
    (h2 : ∀ p ∈ Q, ∀ q ∈ Q, aux_sym_5591 (D.θ p) (D.θ q) → p = q) :
    Q.card ≤ K * (Fintype.card (aux_sym_6554 r → aux_sym_6119 g M) * (Γ.card * (box (g + r) ((N + 2) ^ e)).card)) := by
  classical
  have aux_sym_9404 := b.aux_sym_9596 g r M c 𝒯 hg
  choose Z aux_sym_7014 aux_sym_619 using aux_sym_2832.C.aux_ne_zero_lem_415 (g := g) (M := M) D.symm
  have d2 : ∀ o i, ((Z o).β' i).degree ≤ δ := fun o i => (aux_sym_7014 o i).trans_le (by omega)
  obtain ⟨n, hn⟩ := aux_sym_2832.C.aux_eq_lem_16590 D
  have key : ∀ p : Q, ∃ o, ∃ γ ∈ Γ, ∃ H ∈ box (g + r) ((N + 2) ^ e), ∃ y, AuxNs3229 γ ∧ auxDef_5027 y ∧ y ∈ aux_sym_94 H ∧
      AuxNs2290 Empty ((4 * ((g + r) * (g + r)) + 1) * 2) (aux_sym_10990 fun x => (H x : ℂ)) ∧ S = aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_47 γ⁻¹.1 '' aux_sym_94 H) ∧
      aux_sym_47 γ⁻¹.1 y ∈ aux_sym_304 D c₀ j s (Z o) ∧ aux_sym_5591 (D.θ p) (D.θ (aux_sym_47 γ⁻¹.1 y)) := fun ⟨p, hp⟩ => by
    obtain ⟨a1, a2, a3⟩ := h1 p hp
    have m := aux_sym_4359 cl a1
    choose o ho using (aux_sym_9404.off p m).2
    obtain ⟨aux_sym_5404, -, -, _, -, aux_sym_9087⟩ := (b.fld_1274 g r M c 𝒯 hg 𝔲 D).2 _ p (aux_sym_619 o p m ho)
    obtain ⟨-, -, -, aux_sym_6544⟩ := ((l.fld_1691 g r).2.2 p m).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ : ∃ q ∈ aux_sym_179 (aux_decl_215 g 𝔲) p, q ∈ (Z o).Z :=
      ⟨_, aux_sym_6544.ge ⟨_, (aux_sym_9087.self_of_nhdsWithin m).1, rfl⟩, (aux_sym_9087.self_of_nhdsWithin m).2⟩
    have aux_sym_9160 : aux_sym_5591 (D.θ p) (D.θ q) := (D.sep p m q aux_sym_1323.1).2 (aux_mem_lem_2483 _ aux_sym_1323)
    obtain ⟨γ, hγ, H, hH, y, i, aux_sym_2778, y2, h_step_28263, aux_sym_9215, h_step_20990⟩ := aux_sym_2804 G l b aux_sym_1009 hg ms hΓ D h (aux_lem_14402 cl a1 aux_sym_1323.1 aux_sym_9160)
    refine ⟨o, γ, hγ, H, hH, y, i, aux_sym_2778, y2, h_step_28263, h_step_20990, aux_mem_lem_2643 d1 (d2 o) ⟨⟨aux_sym_5404 aux_sym_1323, aux_sym_1492⟩, ?_⟩ (aux_sym_9938 G l (aux_lem_7420 l i) aux_sym_2778.1) aux_sym_9215,
      aux_sym_2832.C.aux_lem_29024 aux_sym_9160 (aux_sym_2832.C.aux_lem_7989 hn aux_sym_9215)⟩
    obtain ⟨t, t0, e⟩ := aux_sym_9160
    refine ⟨by rw [e]; exact mul_ne_zero t0 a2, Eq.trans (funext fun k => ?_) a3⟩
    simp only [Function.comp, F.aux_sym_138, e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ t0]
  choose o γ aux_sym_5336 H aux_sym_5555 y aux_sym_3657 aux_sym_9236 aux_sym_4183 aux_sym_7150 aux_sym_9378 aux_sym_7587 aux_sym_1301 using key
  rw [← Fintype.card_coe Q, ← Finset.card_univ (α := Q), ← Finset.card_univ (α := aux_sym_6554 r → aux_sym_6119 g M), ← Finset.card_product,
    ← Finset.card_product]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun p => (o p, γ p, H p)) (fun p _ => Finset.mem_product.2
    ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨aux_sym_5336 p, aux_sym_5555 p⟩⟩) K fun x _ => not_lt.1 fun hC => ?_
  obtain ⟨p₁, U, hC, hU⟩ : ∃ (p₁ : Q) (U : Finset Q), K < U.card ∧ ∀ p ∈ U, o p = o p₁ ∧ γ p = γ p₁ ∧ H p = H p₁ := by
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hC)
    exact ⟨p₁, _, hC, fun p hp => by
      simpa only [Prod.mk.injEq] using (Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp₁).2.symm⟩
  obtain ⟨𝒬, aux_sym_1323, aux_sym_1492⟩ := aux_sym_7150 p₁
  obtain ⟨β, β', _, f, u, f1, f2⟩ := mvpoly_complex_iff_lem_18 D c₀ j s (Z (o p₁)) d1 (d2 _) (aux_decl_285 G l b) hg.aux_sym_5190.1
    (dvd_trans ⟨2, rfl⟩ hg.aux_sym_5190.2.1) (aux_lem_7420 l (aux_sym_3657 p₁))
  have aux_sym_2616 := fun p hp => (f2 _ (aux_sym_9236 p).1).2 (by rw [← (hU p hp).1, ← (hU p hp).2.1]; exact aux_sym_7587 p)
  obtain ⟨_, a, T, t1, t2, ⟨t, aux_sym_9222, aux_sym_8421⟩, aux_sym_9739⟩ := aux_sym_4293 𝒬 β (U.image y) f Subtype.val (fun k => ⟨f1 k, fun _ => trivial⟩)
    (fun P => (aux_sym_1323 P.1 P.2).trans d3) (Finset.forall_mem_image.2 fun p hp => ⟨aux_sym_9236 p, (aux_sym_2616 p hp).1,
      fun d P => (aux_sym_1492 d _ (aux_sym_9236 p).1).2 (by rw [← (hU p hp).2.2]; exact (aux_sym_4183 p).2) P.1 P.2⟩) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => Subtype.ext (h2 _ p.2 _ p'.2 (aux_sym_2832.C.aux_lem_29024 (aux_sym_1301 p) (by
        rw [e, (hU p hp).2.1, ← (hU p' hp').2.1]; exact aux_lem_7253 (aux_sym_1301 p'))))])
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 a
  refine aux_sym_8421 ((complex_dist_eq_of_eventually_lem t1.1 ((aux_lem_16471 d1 (d2 (o p₁)) b hg hc).image (aux_sym_47 (γ p₁).1)) ?_ t aux_sym_9222).trans t2)
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos, eventually_all.2 fun k =>
    (eval_of_mvpoly_complex_lem_15 (of_complex_lem_331 b t1 M) (u k) 0 (mem_ball_self one_pos)).continuousAt.eventually_ne (y := 0)
      (show eval (co M (T 0)) (u k) ≠ 0 by rw [t2]; exact (aux_sym_2616 p hp).2 k)] with t a1 a2
  have m := t1.2 t a1
  obtain ⟨a3, d, aux_sym_6438⟩ := aux_sym_9739 t a1
  have := aux_sym_3653 G l (aux_lem_7420 l (aux_sym_3657 p₁)) m
  rw [inv_inv] at this
  exact ⟨_, ⟨(aux_sym_9378 p₁).ge (aux_mem_lem_2483 _ ⟨_, ⟨m, (aux_sym_1492 d _ m).1 fun P h => aux_sym_6438 ⟨P, h⟩⟩, rfl⟩), (f2 _ m).1 ⟨a3, a2⟩⟩, this⟩

end aux_sym_2832.aux_sym_3964
