import Proofs.Matrix.MatrixSubgroupComplexIff
import Proofs.Derivation.DerivationMvpolyMatrix93
import Proofs.Matrix.MatrixLinearMapComplexEq11
import Proofs.Matrix.MatrixSubmoduleLinearMap16
import Proofs.Matrix.MatrixDetFinrankEqZero
import Proofs.Matrix.MatrixDetSubmoduleNeZero18

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_10278.aux_sym_7733
open Matrix MvPolynomial Filter Topology aux_sym_6671.aux_sym_10665.P aux_sym_6671.L
open aux_sym_6671.aux_sym_7103 (aux_sym_1701)
open aux_sym_6671.aux_sym_7103.P (iff_of_complex_lem_70)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_298.aux_sym_9507 (aux_lem_7335)
open aux_sym_9078.F (aux_sym_4014 aux_sym_138)
open W (auxDef_194 AuxNs79 AuxNs2084 AuxNs173 aux_sym_4529)
variable {D : AuxStruct54} {M k k' : ℕ} {f f' : aux_sym_3583 D.n ℝ → ℂ}

theorem aux_sym_5190 (p : 0 < M) (d : 3 ∣ M) : AuxNs5727 D (D.aux_sym_5807 M) ((D.aux_sym_5807 M).relIndex (D.aux_sym_5807 3)) := by
  have : NeZero M := ⟨p.ne'⟩
  let ψ : aux_sym_5046 D.n ℤ →+* aux_sym_5046 D.n (ZMod M) := (Int.castRingHom (ZMod M)).mapMatrix
  have : Finite (aux_sym_5046 D.n (ZMod M)) := inferInstanceAs (Finite (Fin D.n → Fin D.n → ZMod M))
  have le : ((Units.map ψ.toMonoidHom).comp (D.aux_sym_5807 3).subtype).ker ≤ (D.aux_sym_5807 M).subgroupOf (D.aux_sym_5807 3) := fun γ h => by
    have z : ψ (γ.1.1 - 1) = 0 := by rw [map_sub, map_one, sub_eq_zero]; exact congrArg Units.val h
    exact Subgroup.subset_closure ⟨aux_lem_7335 γ.2, fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 (congrFun₂ z i j)⟩
  exact ⟨Subgroup.closure_mono fun γ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩,
    Nat.pos_of_ne_zero (Subgroup.finiteIndex_of_le le).index_ne_zero, le_rfl⟩
theorem aux_lem_6664 (h : D.AuxStruct153 M k f) (h' : D.AuxStruct153 M k' f') : D.AuxStruct153 M (k + k') fun y => f y * f' y :=
  ⟨(aux_sym_10006 D).mul_mem h.1 h'.1, fun γ m y hy => by
    beta_reduce
    rw [h.2 γ m y hy, h'.2 γ m y hy, pow_add, mul_mul_mul_comm]⟩
theorem aux_lem_22914 (h : D.AuxStruct153 M k f) (h' : D.AuxStruct153 M k f') : D.AuxStruct153 M k fun y => f y - f' y :=
  ⟨(aux_sym_10006 D).sub_mem h.1 h'.1, fun γ m y hy => by
    beta_reduce
    rw [h.2 γ m y hy, h'.2 γ m y hy, mul_sub]⟩
theorem aux_sym_7250 (h : D.AuxStruct153 M k f) (a : ℕ) : D.AuxStruct153 M (k * a) fun y => f y ^ a :=
  ⟨(aux_sym_10006 D).pow_mem h.1 a, fun γ m y hy => by
    beta_reduce
    rw [h.2 γ m y hy, mul_pow, pow_mul]⟩
theorem aux_iff_lem_1084 {r : ℕ} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ} (s : Span D D.X (D.AuxStruct153 M k) z) :
    D.AuxStruct153 M k f ↔ ∃ f' ∈ Submodule.span ℂ (Set.range fun i y => z y i), Set.EqOn f f' D.X := by
  refine ⟨fun h => ?_, fun ⟨f', m, e⟩ => ?_⟩
  · obtain ⟨b, hb⟩ := s.2 f h
    exact ⟨_, (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨b, rfl⟩, fun y hy => (hb y hy).trans (Finset.sum_apply y _ fun i => b i • fun y => z y i).symm⟩
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 m
  refine ⟨aux_sym_9876 (sum_mem (S := aux_sym_10006 D) fun i _ => (aux_sym_10006 D).smul_mem (s.1 i).1 (b i)) e, fun γ m y hy => ?_⟩
  rw [e hy, e (aux_sym_9938 (aux_lem_7335 m) hy), Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (congrArg (b i * ·) ((s.1 i).2 γ m y hy)).trans (mul_left_comm _ _ _)
theorem aux_sym_1033 : F.auxDef_6035 := aux_lem_13045 aux_lem_25823 aux_lem_31058
theorem aux_subset_lem_8 : D.X ⊆ closure {x | D.aux_sym_3590 x} := fun x hx =>
  closure_mono (fun _ => And.right) ((aux_sym_1033 D).2.2 ⊤ x ⟨hx, fun _ _ _ _ => trivial, aux_lem_29828⟩)
theorem aux_decl_381 {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {x : aux_sym_3583 D.n ℝ} {i : κ} (n : θ x i ≠ 0) {Q : MvPolynomial κ ℂ}
    (q : Q.IsHomogeneous k) : eval (θ x) Q = θ x i ^ k * eval (aux_sym_138 θ i x) Q :=
  (congrArg (eval · Q) (show θ x = θ x i • aux_sym_138 θ i x from _root_.funext fun _ => (mul_div_cancel₀ _ n).symm)).trans (aux_sym_4804.aux_lem_5346 q _ _)

theorem aux_lem_1410 (aux_sym_3011 : auxDef_8152) (c : AuxStruct68 D) (b : aux_sym_6058 D) {w r Δ g e : ℕ} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ} (E : AuxNs79 D M w z Δ) (aux_sym_5690 : ∀ y ∈ D.X, z y ≠ 0)
    {A : Set _} {B : ℝ} (aux_sym_3644 : AuxNs2084 D M (2 * w) A) (hA : ∀ y ∈ A, D.sd y = 0 ∧ AuxNs173 B (z y)) {κ ι : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ}
    (wt : AuxStruct23.aux_sym_7418 D M θ k) (al : ∀ x, D.aux_sym_3590 x → ∃ i, θ x i ≠ 0 ∧ ∀ j, aux_sym_1701 (aux_sym_138 θ i x j)) {G : ι → aux_sym_3583 D.n ℝ → ℂ} (g1 : ∀ J, D.AuxStruct153 M g (G J))
    (g2 : ∀ y ∈ D.X, ∃ J, G J y ≠ 0) (aux_sym_8244 : ∀ x, D.aux_sym_3590 x → ∀ I J, aux_sym_1701 (G I x / G J x)) (aux_sym_6602 : w + g = k * e) :
    ∃ P : Fin r → MvPolynomial κ ℂ, (∀ i, (P i).IsHomogeneous e ∧ ∀ μ, IsAlgebraic ℚ ((P i).coeff μ)) ∧
      (∃ y ∈ D.X, ∃ i, eval (θ y) (P i) ≠ 0) ∧ ∀ y ∈ D.X, ∃ s : ℂ, (fun i => eval (θ y) (P i)) = s • z y := by
  choose P p1 p2 using fun i J => (wt.2 e _).1 (aux_sym_6602 ▸ aux_lem_6664 (E.aux_sym_4243 i) (g1 J))
  obtain ⟨x₀, x0⟩ := closure_nonempty_iff.1 ⟨_, aux_subset_lem_8 (aux_sym_4150 (D := D))⟩
  obtain ⟨i₀, n1⟩ := Function.ne_iff.1 (aux_sym_5690 x₀ x0.1)
  obtain ⟨J₀, aux_sym_6544⟩ := g2 x₀ x0.1
  obtain ⟨c₀, aux_sym_1186, aux_sym_9071⟩ := al x₀ x0
  obtain ⟨l, Λ, l1, aux_sym_1247, aux_sym_2187⟩ := aux_sym_7103.P.proj κ (right_ne_zero_of_mul (((p2 i₀ J₀ x₀ x0.1).trans (aux_decl_381 aux_sym_1186 (p1 i₀ J₀))).symm.trans_ne
    (mul_ne_zero n1 aux_sym_6544)))
  have aux_sym_1323 := fun i J => (aux_sym_2187 (P i J)).1 e (p1 i J)
  have key : ∀ x, D.aux_sym_3590 x → ∀ i I j J α β, aux_sym_1701 α → aux_sym_1701 β → z x i * G I x * α = z x j * G J x * β →
      eval (θ x) (map aux_sym_4014.subtype (Λ (P i I))) * α = eval (θ x) (map aux_sym_4014.subtype (Λ (P j J))) * β := fun x h i I j J α β a a' u => by
    obtain ⟨t, t1, t2⟩ := al x h
    rw [p2 i I x h.1, p2 j J x h.1, aux_decl_381 t1 (p1 i I), aux_decl_381 t1 (p1 j J), mul_assoc, mul_assoc] at u
    rw [aux_decl_381 t1 (aux_sym_1323 i I), aux_decl_381 t1 (aux_sym_1323 j J), mul_assoc, mul_assoc, (aux_sym_2187 _).2 _ t2, (aux_sym_2187 _).2 _ t2, ← aux_sym_1247 _ _ a, ← aux_sym_1247 _ _ a',
      mul_left_cancel₀ (pow_ne_zero _ t1) u]
  have aux_sym_9878 : eval (θ x₀) (map aux_sym_4014.subtype (Λ (P i₀ J₀))) ≠ 0 := by
    rw [aux_decl_381 aux_sym_1186 (aux_sym_1323 _ _), (aux_sym_2187 _).2 _ aux_sym_9071, l1, mul_one]; exact pow_ne_zero _ aux_sym_1186
  have aux_sym_1492 : ∀ i μ, IsAlgebraic ℚ ((map aux_sym_4014.subtype (Λ (P i J₀))).coeff μ) := fun i μ => by
    rw [coeff_map]; exact iff_of_complex_lem_70.1 (Subtype.prop _)
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin r → ι → MvPolynomial κ ℂ, ∀ i J, map aux_sym_4014.subtype (Λ (P i J)) = Q i J := ⟨_, fun _ _ => rfl⟩
  simp only [hQ] at aux_sym_1323 aux_sym_1492 key aux_sym_9878
  have aux_sym_8277 : ∀ i J, D.AuxStruct153 M (w + g) fun y => eval (θ y) (Q i J) := fun i J => aux_sym_6602 ▸ (wt.2 e _).2 ⟨_, aux_sym_1323 i J, fun _ _ => rfl⟩
  have : Nonempty ι := ⟨J₀⟩
  choose! τ hτ using g2
  have con : ∀ i I J, Set.EqOn (fun x => eval (θ x) (Q i I) * G J x) (fun x => eval (θ x) (Q i J) * G I x) D.X := fun i I J =>
    Set.EqOn.of_subset_closure (s := {x | D.aux_sym_3590 x}) (fun x h => by
      have := key x h i I i J _ _ (aux_sym_8244 x h J (τ x)) (aux_sym_8244 x h I (τ x)) (by ring)
      rwa [mul_div_assoc', mul_div_assoc', div_left_inj' (hτ x h.1)] at this) (continuous_lem_21 c (aux_lem_6664 (aux_sym_8277 i I) (g1 J)).1.1)
      (continuous_lem_21 c (aux_lem_6664 (aux_sym_8277 i J) (g1 I)).1.1) (fun _ q => q.1) aux_subset_lem_8
  obtain ⟨u, hu⟩ : ∃ u : Fin r → aux_sym_3583 D.n ℝ → ℂ, ∀ i J, ∀ y ∈ D.X, eval (θ y) (Q i J) = u i y * G J y :=
    ⟨fun i y => eval (θ y) (Q i (τ y)) / G (τ y) y, fun i J y hy => by
      rw [div_mul_eq_mul_div, eq_div_iff (hτ y hy)]; exact con i J (τ y) hy⟩
  have aux_sym_4002 : ∀ i, D.AuxStruct153 M w (u i) := fun i => aux_iff_lem_1079.1 (aux_sym_3011 D _ _ w g _ _ _ E.pos.1 b (aux_sym_5190 E.pos.2.1 E.pos.2.2.1) (aux_iff_lem_1079.2 (aux_sym_8277 i J₀))
    (aux_iff_lem_1079.2 (g1 J₀)) ⟨x₀, x0.1, aux_sym_6544⟩ ((aux_sym_8271 c).2 fun v aux_sym_6589 => by
      have n := hτ _ (c.bij.1 v aux_sym_6589).1
      have a := complex_lem_354 c (g1 (τ (c.pt v))).1.1 v aux_sym_6589
      exact (((complex_lem_354 c (aux_sym_8277 i (τ (c.pt v))).1.1 v aux_sym_6589).div a n).congr (((a.continuousAt.eventually_ne n).and
        (c.op.1.eventually_mem aux_sym_6589)).mono fun v' m => (div_eq_iff m.1).2
          (hu i _ _ (c.bij.1 v' m.2).1))).differentiableAt.differentiableWithinAt) (hu i J₀))
  refine ⟨fun i => Q i J₀, fun i => ⟨aux_sym_1323 i J₀, aux_sym_1492 i⟩, ⟨x₀, x0.1, i₀, aux_sym_9878⟩, fun y hy => ?_⟩
  obtain ⟨j, n⟩ := Function.ne_iff.1 (aux_sym_5690 y hy)
  refine ⟨u j y * G J₀ y / z y j, _root_.funext fun i => ?_⟩
  have par := aux_sym_3644.2 _ (two_mul w).ge _ (aux_lem_22914 (aux_lem_6664 (aux_sym_4002 i) (E.aux_sym_4243 j)) (aux_lem_6664 (aux_sym_4002 j) (E.aux_sym_4243 i))) (fun x m => by
    obtain ⟨a1, -, s, s0, a2⟩ := hA x m
    have hx := aux_sym_3644.1 m
    have := key x (((aux_sym_1033 D).2.1 x hx).2 a1) i (τ x) j (τ x) _ _ ((a2 j).1.isAlgebraic.extendScalars Int.cast_injective)
      ((a2 i).1.isAlgebraic.extendScalars Int.cast_injective) (by ring)
    rw [hu _ _ x hx, hu _ _ x hx] at this
    exact mul_left_cancel₀ (mul_ne_zero (hτ x hx) s0) (by linear_combination this)) y hy
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, hu _ _ y hy]
  linear_combination G J₀ y * par

theorem aux_sym_9445 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_9575 : F.AuxNs4347) (aux_sym_1771 : aux_sym_298.auxDef_11976) (wo : aux_sym_298.complexDef_385) (aux_sym_8253 : aux_sym_2902.complexDef_375) (pc : aux_sym_2902.aux_sym_5976) (hk : aux_sym_2902.aux_sym_7685) (aux_sym_3011 : auxDef_8152) (S : aux_sym_10109) : complexDef_314 S :=
  fun D M w r z Δ A B b E sp aux_sym_3644 hA => by
  generalize S.C D = C
  obtain ⟨-, p, d, aux_sym_6643, -⟩ := E.pos
  obtain ⟨c, -⟩ := aux_sym_1771 D
  have aux_sym_10256 := aux_lem_15211 aux_lem_25823 aux_lem_31058 aux_lem_6194 aux_lem_11768
  have wz := aux_sym_2902.Ab.aux_sym_7368 aux_lem_25823 aux_lem_31058 aux_sym_10256
  have bs := (C.base M p d).1
  obtain ⟨k, wt⟩ := bs.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero wt.1.ne'
  obtain ⟨a, a0, ha⟩ := aux_sym_7103.P.aux_sym_7043 c a2 aux_lem_8125 aux_sym_10256 aux_sym_1033 aux_sym_9575 wo wz aux_sym_8253 pc hk p d wt
  obtain ⟨⟨β, hβ⟩, -⟩ := aux_sym_7188.MatrixLinearMapNs.aux_sym_2103 aux_lem_25823 aux_lem_31058 aux_sym_1771 D
  have al : ∀ x, D.aux_sym_3590 x → ∃ i, C.θ M x i ≠ 0 ∧ ∀ j, aux_sym_1701 (aux_sym_138 (C.θ M) i x j) := fun x h => (Function.ne_iff.1 (bs.model.ne x h.1)).imp
    fun i n => ⟨n, aux_sym_7103.P.aux_lem_7978 a2 aux_sym_1033 aux_sym_9575 pc hk p d h ((aux_lem_8125 D 1).2 1 (aux_lem_7335 (D.aux_sym_5807 1).one_mem)) i⟩
  have aux_sym_4243 : ∀ i, D.AuxStruct153 M (k + 1) fun y => C.θ M y i := fun i =>
    mul_one (k + 1) ▸ (wt.2 1 _).2 ⟨X i, isHomogeneous_X ℂ i, fun y _ => (eval_X i).symm⟩
  refine ⟨aux_sym_6643, fun f => aux_iff_lem_1084 sp, w * (1 + k * (c.N + 1)), aux_lem_1410 aux_sym_3011 c b E (fun y hy n => ?_) aux_sym_3644 hA wt al
    (G := fun (J : Fin (c.N + 1) → _) y => aux_sym_2902.aux_decl_357 c (fun i x => C.θ M x (J i)) y ^ (k * w))
    (fun J => aux_sym_7250 (wo D c M _ (fun i x => C.θ M x (J i)) fun i => aux_sym_4243 _) _) (fun y hy => ?_) (fun x h I J => ?_) (by ring)⟩
  · obtain ⟨J, aux_sym_5952⟩ := E.aux_sym_8220 β hβ y hy
    exact aux_sym_5952 (det_eq_zero_of_column_eq_zero 0 fun j => congrFun n (J j))
  · have : ∃ J : Fin (c.N + 1) → _, aux_sym_2902.aux_decl_357 c (fun i x => C.θ M x (J i)) y ≠ 0 := by
      first | exact (wz D M _ _ _ p d bs c y hy).2 | exact (wz D M _ _ _ bs c y hy).2 | exact (wz D M _ _ _ p bs c y hy).2
    exact this.imp fun J n => pow_ne_zero _ n
  obtain ⟨i, n, t⟩ := al x h
  obtain ⟨Q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := ha I
  obtain ⟨Q', r1, r2, aux_sym_1252⟩ := ha J
  have ev : ∀ Q : MvPolynomial _ ℂ, (∀ ν, aux_sym_1701 (Q.coeff ν)) → eval (aux_sym_138 (C.θ M) i x) Q ∈ aux_sym_4014 := fun Q h => by
    rw [eval_eq]
    exact sum_mem fun ν _ => mul_mem (iff_of_complex_lem_70.2 (h ν)) (prod_mem fun j _ => pow_mem (iff_of_complex_lem_70.2 (t j)) _)
  rw [← div_pow]
  refine (IsAlgebraic.of_pow wt.1 ?_).pow _
  rw [div_pow, aux_sym_4257 x h.1, aux_sym_1252 x h.1, mul_div_mul_left _ _ a0, aux_decl_381 n aux_sym_1323, aux_decl_381 n r1, mul_div_mul_left _ _ (pow_ne_zero _ n)]
  exact iff_of_complex_lem_70.1 (div_mem (ev Q aux_sym_1492) (ev Q' r2))

end aux_sym_6671.aux_sym_10278.aux_sym_7733
