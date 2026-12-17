import Proofs.Matrix.MatrixFinrankSubmodule32
import Proofs.Matrix.MatrixComplexFinsetMem2

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.B
open Matrix Module Complex aux_sym_2832 aux_sym_2832.AuxNs5361 aux_sym_2832.LT.AuxNs4376
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_2941 Lie aux_sym_822)
open aux_sym_2832.aux_sym_604 (aux_sym_3452 aux_mem_lem_1202)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g₁ r₁ g r j : ℕ}

section
variable (R : Type) [CommRing R]
def aux_sym_1112 (g₁ r₁ g r : ℕ) : (AuxNs196 (g₁ + r₁) R × AuxNs196 (g + r) R) →ₐ[R] AuxNs196 ((g₁ + g) + (r₁ + r)) R := AlgHom.ofLinearMap
  ⟨⟨fun p => aux_sym_5776 p.1 p.2, fun _ _ => (aux_eq_lem_11550 ..).symm⟩, fun _ _ => (aux_eq_lem_7029 ..).symm⟩ aux_eq_lem_9278 fun _ _ => (aux_eq_lem_10236 ..).symm
theorem aux_lem_419 (A B : AuxNs196 0 R) : A = B := Matrix.ext fun i => by rcases i with i | i <;> exact i.elim0
def aux_decl_148 (X : Type) [Ring X] [Algebra R X] : X →ₐ[R] AuxNs196 0 R := AlgHom.ofLinearMap 0 (aux_lem_419 R _ _) fun _ _ => aux_lem_419 R _ _
def aux_sym_212 {X Y : Type} [Ring X] [Algebra R X] [Ring Y] [Algebra R Y] (f : (Fin j → X) →ₐ[R] Y) : (Fin (j + 1) → X) →ₐ[R] Y × X :=
  (f.comp (Pi.algHom R _ fun i => Pi.evalAlgHom R _ i.castSucc)).prod (Pi.evalAlgHom R _ (Fin.last j))
def aux_sym_9404 : (j : ℕ) → (Fin j → AuxNs196 (g + r) R) →ₐ[R] AuxNs196 (g * j + r * j) R
  | 0 => aux_decl_148 R _
  | j + 1 => (aux_sym_1112 R (g * j) (r * j) g r).comp (aux_sym_212 R (aux_sym_9404 j))
def aux_decl_11 : (j : ℕ) → (Fin j → AuxNs196 g R) →ₐ[R] AuxNs196 (g * j) R
  | 0 => aux_decl_148 R _
  | j + 1 => (aux_sym_1112 R (g * j) 0 g 0).comp (aux_sym_212 R (aux_decl_11 j))
variable {R}
theorem aux_eq_lem_12380 {X : Type} {A B : Fin (j + 1) → X} (h : Fin.init A = Fin.init B) (h' : A (Fin.last j) = B (Fin.last j)) : A = B :=
  funext (Fin.forall_fin_succ'.2 ⟨congrFun h, h'⟩)
theorem aux_injective_lem_375 : ∀ j, Function.Injective (aux_sym_9404 (g := g) (r := r) R j)
  | 0 => fun _ _ _ => Subsingleton.elim _ _
  | j + 1 => fun _ _ h => have := aux_eq_lem_10105 (g₁ := g * j) (r₁ := r * j) h; aux_eq_lem_12380 (aux_injective_lem_375 j this.1) this.2
theorem aux_injective_lem_176 : ∀ j, Function.Injective (aux_decl_11 (g := g) R j)
  | 0 => fun _ _ _ => Subsingleton.elim _ _
  | j + 1 => fun _ _ h => have := aux_eq_lem_10105 (g₁ := g * j) (r₁ := 0) (r := 0) h; aux_eq_lem_12380 (aux_injective_lem_176 j this.1) this.2
theorem aux_lem_20344 : ∀ j (A : Fin j → AuxNs196 (g + r) R), aux_sym_2941 (aux_sym_9404 R j A) → ∀ i, aux_sym_2941 (A i)
  | 0, _, _ => fun i => i.elim0
  | j + 1, A, h => have := (aux_iff_lem_429 (g₁ := g * j) (r₁ := r * j)).1 h; Fin.forall_fin_succ'.2 ⟨aux_lem_20344 j (Fin.init A) this.1, this.2⟩
theorem aux_eq_zero_lem_2077 : ∀ j (A : Fin j → AuxNs196 g R), (∀ i, aux_sym_2941 (A i)) → aux_sym_2941 (aux_decl_11 R j A)
  | 0, _, _ => aux_lem_419 R _ _
  | j + 1, A, h => (aux_iff_lem_429 (g₁ := g * j) (r₁ := 0) (r := 0)).2 ⟨aux_eq_zero_lem_2077 j (Fin.init A) fun _ => h _, h _⟩
theorem aux_eq_lem_15871 (c : R) : ∀ j (A : Fin j → AuxNs196 (g + r) R), (∀ k, aux_sym_9404 R j A *ᵥ low R (g * j) k = c • low R (g * j) k) →
    ∀ i k, A i *ᵥ low R g k = c • low R g k
  | 0, _, _ => fun i => i.elim0
  | j + 1, A, h => have := (aux_iff_lem_94 (g₁ := g * j) (r₁ := r * j) c).1 h; Fin.forall_fin_succ'.2 ⟨aux_eq_lem_15871 c j (Fin.init A) this.1, this.2⟩
theorem aux_lem_9259 (A : AuxNs196 (g₁ + r₁) R) (B : AuxNs196 (g + r) R) : aux_sym_8626 (aux_sym_5776 A B) = aux_sym_5776 (r₁ := 0) (r := 0) (aux_sym_8626 A) (aux_sym_8626 B) :=
  aux_eq_lem_4159 (r₁ := 0) (r := 0) fun u v => by
    have aux_sym_9982 : ∀ u : aux_sym_6975 g₁ ⊕ aux_sym_6975 g, Sum.map (Fin.castAdd (n := g₁ + g) (r₁ + r)) (Fin.castAdd (n := g₁ + g) (r₁ + r)) (auxDef_13620 g₁ 0 g 0 u) =
        auxDef_13620 g₁ r₁ g r (Sum.map (Sum.map (Fin.castAdd r₁) (Fin.castAdd r₁)) (Sum.map (Fin.castAdd r) (Fin.castAdd r)) u) := by
      rintro ((a | a) | (a | a))
      exacts [(congrArg _ ((aux_sym_526 _).trans (congrArg Sum.inl (aux_eq_lem_6045 (r₁ := 0) a)))).trans ((aux_sym_526 _).trans (congrArg Sum.inl (aux_eq_lem_6045 a))).symm,
        (congrArg _ ((aux_sym_8757 _).trans (congrArg Sum.inr (aux_eq_lem_6045 (r₁ := 0) a)))).trans ((aux_sym_8757 _).trans (congrArg Sum.inr (aux_eq_lem_6045 a))).symm,
        (congrArg _ ((aux_sym_2559 _).trans (congrArg Sum.inl (aux_eq_lem_16402 (r := 0) a)))).trans ((aux_sym_2559 _).trans (congrArg Sum.inl (aux_eq_lem_16402 a))).symm,
        (congrArg _ ((aux_sym_2345 _).trans (congrArg Sum.inr (aux_eq_lem_16402 (r := 0) a)))).trans ((aux_sym_2345 _).trans (congrArg Sum.inr (aux_eq_lem_16402 a))).symm]
    refine ((congrArg₂ (aux_sym_5776 A B) (aux_sym_9982 u) (aux_sym_9982 v)).trans ((aux_sym_6658 ..).trans ?_)).trans (aux_sym_6658 ..).symm
    rcases u with u | u <;> rcases v with v | v <;> rfl
theorem aux_eq_zero_lem_678 : ∀ j (A : Fin j → AuxNs196 (g + r) R), aux_sym_8626 (aux_sym_9404 R j A) = aux_decl_11 R j fun i => aux_sym_8626 (A i)
  | 0, _ => aux_lem_419 R _ _
  | j + 1, A => (aux_lem_9259 (aux_sym_9404 R j (Fin.init A)) _).trans (congrArg (aux_sym_5776 (r₁ := 0) (r := 0) · _) (aux_eq_zero_lem_678 j _))
variable {S : Type} [CommRing S] {f : R → S} (h : f 0 = 0)
include h
theorem aux_eq_lem_12074 : ∀ j (A : Fin j → AuxNs196 (g + r) R), (aux_sym_9404 R j A).map f = aux_sym_9404 S j fun i => (A i).map f
  | 0, _ => aux_lem_419 S _ _
  | j + 1, A => (aux_eq_lem_6203 f h (aux_sym_9404 R j (Fin.init A)) _).trans (congrArg (aux_sym_5776 · _) (aux_eq_lem_12074 j _))
theorem aux_eq_zero_lem_1666 : ∀ j (A : Fin j → AuxNs196 g R), (aux_decl_11 R j A).map f = aux_decl_11 S j fun i => (A i).map f
  | 0, _ => aux_lem_419 S _ _
  | j + 1, A => (aux_eq_lem_6203 (r₁ := 0) (r := 0) f h (aux_decl_11 R j (Fin.init A)) _).trans (congrArg (aux_sym_5776 (r₁ := 0) (r := 0) · _) (aux_eq_zero_lem_1666 j _))
end
theorem complex_eq_lem_725 (A : Fin j → AuxNs196 (g + r) ℚ) : toC (aux_sym_9404 ℚ j A) = aux_sym_9404 ℂ j fun i => toC (A i) := aux_eq_lem_12074 Rat.cast_zero j A
theorem aux_lem_2235 : ∀ j, Function.Injective (aux_sym_3452 (g := g) (r := r) j)
  | 0 => fun _ _ _ => Subsingleton.elim _ _
  | j + 1 => fun _ _ h => have := fromBlocks_inj.1 ((reindex (aux_sym_6586 (g * j) (r * j) g r) _).injective h)
    aux_eq_lem_12380 (aux_lem_2235 j this.1) this.2.2.2
theorem aux_lem_2143 : ∀ j (T : Fin j → aux_sym_3628 (g + r)), aux_sym_3452 j T ∈ aux_sym_10858 (g * j) (r * j) → ∀ i, T i ∈ aux_sym_10858 g r
  | 0, _, _ => fun i => i.elim0
  | j + 1, T, h => have := (aux_iff_lem_1123 (aux_sym_3452 j (Fin.init T)) _).1 h; Fin.forall_fin_succ'.2 ⟨aux_lem_2143 j _ this.1, this.2⟩
theorem aux_eq_lem_2740 {X : Type} [Ring X] (G : Fin j → X) (i : Fin j) (A : X) :
    G * Pi.single i A - Pi.single i A * G = Pi.single i (G i * A - A * G i) := funext fun k => by
  rcases eq_or_ne k i with rfl | h <;> simp [*]
theorem aux_lem_18736 (T : aux_sym_3628 (g + r)) : aux_sym_2974 ⊥ T = aux_sym_2832.aux_decl_364 T :=
  sup_eq_left.2 (LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; simp [(Submodule.mem_bot ℚ).1 h]))
theorem aux_mem_lem_1172 {𝔩 : Lie (g + r)} {T : aux_sym_3628 (g + r)} (o : aux_sym_2832.aux_sym_5787 𝔩 T) : ∀ Z ∈ aux_sym_13 𝔩, aux_sym_8744 T * Z - Z * aux_sym_8744 T ∈ aux_sym_13 𝔩 :=
  show aux_sym_13 𝔩 ≤ (aux_sym_13 𝔩).comap (aux_sym_2962.ad (aux_sym_8744 T)) from Submodule.span_le.2 (by rintro _ ⟨B, b, rfl⟩; exact o.2.2 B b)

variable (a : AuxNs1671.AuxStruct182)
include a
theorem complex_eq_lem_635 : ∀ j (T : Fin j → aux_sym_3628 (g + r)), (∀ i, T i ∈ aux_sym_10858 g r) → aux_sym_8744 (aux_sym_3452 j T) = aux_sym_9404 ℂ j fun i => aux_sym_8744 (T i)
  | 0, _, _ => aux_lem_419 ℂ _ _
  | j + 1, T, h => (aux_eq_lem_13227 a.l.aux_sym_8447 (aux_sym_3452 j (Fin.init T)) _ (aux_mem_lem_1202 (j + 1) T h)).trans (congrArg (aux_sym_5776 · _) (complex_eq_lem_635 j _ fun _ => h _))
theorem aux_lem_20123 : ∀ j, ∀ Z ∈ aux_sym_10858 (g * j) (r * j), ∀ A, aux_sym_8744 Z = aux_sym_9404 ℂ j A → ∃ T, aux_sym_3452 j T = Z
  | 0, _, _, _, _ => ⟨0, Matrix.ext fun i => i.elim0⟩
  | j + 1, Z, m, A, h => by
    obtain ⟨s, T, rfl⟩ := aux_sym_7739 (g₁ := g * j) (r₁ := r * j) a.l.aux_sym_8447 m h
    obtain ⟨T', rfl⟩ := aux_lem_20123 j s ((aux_iff_lem_1123 s T).1 m).1 _ (aux_eq_lem_10105 ((aux_eq_lem_13227 a.l.aux_sym_8447 s T m).symm.trans h)).1
    exact ⟨Fin.snoc T' T, congrArg₂ aux_sym_2836 (congrArg _ (Fin.init_snoc ..)) (Fin.snoc_last ..)⟩
theorem aux_decl_367 : ∃ 𝔨, ∀ Z, aux_sym_2832.aux_sym_7570 𝔨 Z ↔ Z ∈ aux_sym_10858 (g * j) (r * j) ∧ ∃ T, aux_sym_3452 j T = Z := by
  obtain ⟨𝔭, h, h'⟩ := (a.l.fld_1691 (g * j) (r * j)).2.1
  refine ⟨𝔭 ⊓ lieSubalgebraOfSubalgebra ℚ _ (aux_sym_9404 ℚ j).range, fun Z => ⟨fun o => ?_, ?_⟩⟩
  · obtain ⟨A, e⟩ := (Submodule.span_le (p := LinearMap.range (aux_sym_9404 ℂ j).toLinearMap)).2 (by
      rintro _ ⟨_, ⟨-, A, rfl⟩, rfl⟩
      exact ⟨_, (complex_eq_lem_725 A).symm⟩) o.2.2
    exact ⟨o.1, aux_lem_20123 a j Z o.1 A e.symm⟩
  · rintro ⟨m, T, rfl⟩
    exact ⟨m, fun A u => (h A).1 u.1, aux_lem_3956.2 fun f => ⟨aux_lem_3956.1 (h' _ m).1.2.2 f, _,
      ((congrArg (Matrix.map · f) (complex_eq_lem_635 a j T (aux_lem_2143 j T m))).trans (aux_eq_lem_12074 f.map_zero j _)).symm⟩⟩
variable {T : Fin j → aux_sym_3628 (g + r)}
theorem aux_sym_347 {𝔩 : Lie (g * j + r * j)} (o : aux_sym_2832.aux_sym_5787 𝔩 (aux_sym_3452 j T)) (i : Fin j) :
    ∃ 𝔨, aux_sym_2832.aux_sym_5787 𝔨 (T i) ∧ ∀ A, A ∈ aux_sym_13 𝔨 ↔ aux_sym_9404 ℂ j (Pi.single i A) ∈ aux_sym_13 𝔩 := by
  let 𝔨 : Lie (g + r) :=
    { toSubmodule := 𝔩.toSubmodule.comap ((aux_sym_9404 ℚ j).toLinearMap ∘ₗ LinearMap.single ℚ (fun _ => AuxNs196 (g + r) ℚ) i)
      lie_mem' := fun {A B} u v => by
        have := 𝔩.lie_mem (x := aux_sym_9404 ℚ j (Pi.single i A)) (y := aux_sym_9404 ℚ j (Pi.single i B)) u v
        rwa [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, aux_eq_lem_2740, Pi.single_eq_same] at this }
  have e : ∀ A, A ∈ aux_sym_13 𝔨 ↔ aux_sym_9404 ℂ j (Pi.single i A) ∈ aux_sym_13 𝔩 := fun A => by
    rw [aux_lem_3956, aux_lem_3956]
    refine forall_congr' fun f => ?_
    rw [aux_eq_lem_12074 f.map_zero, show (fun k => ((Pi.single i A : Fin j → _) k).map f) = Pi.single i (A.map f) from
      funext (Pi.apply_single (fun _ (v : AuxNs196 (g + r) ℂ) => v.map f) (fun _ => Matrix.map_zero _ f.map_zero) i A)]
    rfl
  have m := aux_lem_2143 j T o.1
  refine ⟨𝔨, ⟨m i, fun A u => ?_, fun A u => (e _).2 ?_⟩, e⟩
  · obtain ⟨s, c, t⟩ := o.2.1 (aux_sym_9404 ℚ j (Pi.single i A)) u
    exact ⟨by simpa only [Pi.single_eq_same] using aux_lem_20344 j _ s i, c, by simpa only [Pi.single_eq_same] using aux_eq_lem_15871 c j _ t i⟩
  · have := aux_mem_lem_1172 o _ ((e _).1 (Submodule.subset_span ⟨A, u, rfl⟩))
    rwa [complex_eq_lem_635 a j T m, ← map_mul, ← map_mul, ← map_sub, aux_eq_lem_2740] at this
theorem aux_lem_16072 {𝔩 : Lie (g + r)} {T : aux_sym_3628 (g + r)} (o : aux_sym_2832.aux_sym_5787 𝔩 T) {Z} (z : Z ∈ aux_sym_13 𝔩) : (1 + I • aux_sym_8744 T) * Z * (1 - I • aux_sym_8744 T) ∈ aux_sym_13 𝔩 := by
  obtain ⟨-, -, a3⟩ := aux_sym_2962.aux_eq_lem_8423 a.l.aux_sym_8447 o.1
  have := sub_mem ((aux_sym_13 𝔩).smul_mem I (aux_mem_lem_1172 o Z z)) ((aux_sym_13 𝔩).smul_mem (2 : ℂ)⁻¹ (aux_mem_lem_1172 o _ (aux_mem_lem_1172 o Z z)))
  generalize aux_sym_8744 T = K at a3 this
  have aux_sym_6438 : ∀ Y, K * (K * Y) = -Y := fun Y => by rw [← mul_assoc, a3, neg_one_mul]
  convert this using 1
  simp only [mul_sub, sub_mul, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
    I_mul_I, mul_assoc, a3, aux_sym_6438, mul_neg]
  module
open AuxNs1671.L (aux_sym_6 aux_iff_lem_347 aux_lem_6245 aux_lem_30043) in
theorem up {𝔩 : Lie (g + r)} (o : ∀ i, aux_sym_2832.aux_sym_5787 𝔩 (T i)) (d : ∀ i k, aux_sym_8744 (T i) - aux_sym_8744 (T k) ∈ aux_sym_13 𝔩) :
    aux_sym_2832.aux_sym_5355 (aux_sym_2832.aux_decl_364 (aux_sym_3452 j T) ⊓ aux_sym_6 _ _) (aux_sym_3452 j T) ≤ (g + r) ^ 2 + ∑ i, aux_sym_2832.aux_sym_5355 (𝔩 ⊓ aux_sym_2832.aux_decl_364 (T i) ⊓ aux_sym_6 g r) (T i) := by
  have m := aux_mem_lem_1202 j T fun i => (o i).1
  have G := complex_eq_lem_635 a j T fun i => (o i).1
  have b := fun i => (a.l.fld_1691 g r).2.2 _ (o i).1
  have n := fun i A u => (LieSubalgebra.mem_normalizer_iff 𝔩 A).1 (((b i).2.2.2.1 𝔩 (o i).2.1).1 (o i) u)
  let 𝔮 : Lie (g * j + r * j) :=
    { toSubmodule := (aux_sym_8463 (fun i => (aux_sym_2832.aux_decl_364 (T i)).toSubmodule) 𝔩.toSubmodule).map (aux_sym_9404 ℚ j).toLinearMap
      lie_mem' := by
        rintro _ _ ⟨A, u, rfl⟩ ⟨B, v, rfl⟩
        refine ⟨A * B - B * A, fun i => ⟨(aux_sym_2832.aux_decl_364 (T i)).lie_mem (u i).1 (v i).1, fun k => ?_⟩, by
          simp only [AlgHom.toLinearMap_apply, map_sub, map_mul, Ring.lie_def]⟩
        convert 𝔩.sub_mem (n k _ (u k).1 _ ((v i).2 k)) (n i _ (v i).1 _ ((u i).2 k)) using 1
        simp only [Ring.lie_def, Pi.sub_apply, Pi.mul_apply, LieSubalgebra.mem_toSubmodule]
        congr! 1
        noncomm_ring }
  have aux_sym_5336 : aux_sym_2832.aux_decl_364 (aux_sym_3452 j T) ≤ 𝔮 := sInf_le (aux_lem_3956.2 fun f => ⟨fun i => (aux_sym_8744 (T i)).map f, fun i => ⟨aux_lem_3956.1 (b i).1.2.2 f, fun k =>
    Matrix.map_sub f f.map_sub _ _ ▸ aux_lem_3956.1 (d i k) f⟩, by rw [G, aux_eq_lem_12074 f.map_zero]; rfl⟩)
  have aux_sym_5555 : aux_sym_13 (aux_sym_2832.aux_decl_364 (aux_sym_3452 j T) ⊓ aux_sym_6 _ _) ≤ (aux_sym_8463 (fun i => aux_sym_13 (aux_sym_2832.aux_decl_364 (T i) ⊓ aux_sym_6 g r)) (aux_sym_13 𝔩)).map (aux_sym_9404 ℂ j).toLinearMap :=
    Submodule.span_le.2 (by
      rintro _ ⟨Z, ⟨u, v⟩, rfl⟩
      obtain ⟨A, w, rfl⟩ := aux_sym_5336 u
      have z := aux_injective_lem_176 j (((aux_eq_zero_lem_678 j A).symm.trans ((aux_iff_lem_347 a).1 v).2).trans (map_zero _).symm)
      exact ⟨_, fun i => ⟨Submodule.subset_span ⟨_, ⟨(w i).1, (aux_iff_lem_347 a).2 ⟨(b i).1.2.1 _ (w i).1, congrFun z i⟩⟩, rfl⟩, fun k =>
        Submodule.subset_span ⟨_, (w i).2 k, Matrix.map_sub _ Rat.cast_sub _ _⟩⟩, (complex_eq_lem_725 A).symm⟩)
  have N := aux_lem_30043 a ((((a.l.fld_1691 _ _).2.2 _ m).1).aux_sym_9307 a.l) (aux_lem_6245 a m)
  have p := fun i => proj (aux_sym_2962.aux_eq_lem_8423 a.l.aux_sym_8447 (o i).1).1 (aux_sym_2962.aux_eq_lem_8423 a.l.aux_sym_8447 (o i).1).2.1
  have P : ∀ A, (1 + I • aux_sym_8744 (aux_sym_3452 j T)) * aux_sym_9404 ℂ j A * (1 - I • aux_sym_8744 (aux_sym_3452 j T)) =
      aux_sym_9404 ℂ j fun i => (1 + I • aux_sym_8744 (T i)) * A i * (1 - I • aux_sym_8744 (T i)) := fun A => by
    rw [G, ← map_one (aux_sym_9404 ℂ j), ← map_smul, ← map_add, ← map_sub, ← map_mul, ← map_mul]; rfl
  have aux_sym_9157 : (4 : ℂ) ≠ 0 := by norm_num
  have := finrank_sum_le_of_submodule_lem ((aux_sym_13 (aux_sym_2832.aux_decl_364 (aux_sym_3452 j T) ⊓ aux_sym_6 _ _)).comap (aux_sym_9404 ℂ j).toLinearMap) (ev (aux_sym_3452 j T) ∘ₗ (aux_sym_9404 ℂ j).toLinearMap)
    (fun i => ev (T i) ∘ₗ LinearMap.proj i) (fun i => aux_sym_5617 (𝔩 ⊓ aux_sym_2832.aux_decl_364 (T i) ⊓ aux_sym_6 g r) (T i)) (fun A u => by
      have := (proj (aux_sym_2962.aux_eq_lem_8423 a.l.aux_sym_8447 m).1 (aux_sym_2962.aux_eq_lem_8423 a.l.aux_sym_8447 m).2.1 (aux_sym_9404 ℂ j A)).1
      rw [P, show (fun i => (1 + I • aux_sym_8744 (T i)) * A i * (1 - I • aux_sym_8744 (T i))) = 0 from funext fun i => (p i _).2 (u i), map_zero,
        map_zero] at this
      exact (smul_eq_zero.1 this.symm).resolve_left aux_sym_9157) fun k A u z i => by
      obtain ⟨B, v, e⟩ := aux_sym_5555 (aux_lem_16072 a N u)
      obtain rfl := aux_injective_lem_375 j (e.trans (P A))
      have w := (v i).2 k
      dsimp only at w
      rw [(p k (A k)).2 z, sub_zero] at w
      rw [aux_eq_lem_5767]
      refine ⟨_, Submodule.smul_mem _ (4 : ℂ)⁻¹ (aux_lem_3956.2 fun f => ⟨⟨aux_lem_3956.1 w f, (aux_lem_3956.1 (v i).1 f).1⟩, (aux_lem_3956.1 (v i).1 f).2⟩), ?_⟩
      rw [map_smul, (p i _).1, inv_smul_smul₀ aux_sym_9157]; rfl
  rwa [Submodule.map_comp, Submodule.map_comap_eq_of_le (aux_sym_5555.trans LinearMap.map_le_range), ← aux_eq_lem_5767, finrank_matrix, finrank_self,
    Fintype.card_fin, mul_one, ← sq] at this
theorem aux_eq_lem_10365 (m : ∀ i, T i ∈ aux_sym_10858 g r) : aux_sym_822 (aux_sym_358 (aux_sym_3452 j T)) = aux_decl_11 ℝ j fun i => aux_sym_822 (aux_sym_358 (T i)) := by
  have e : ∀ g r, ∀ T ∈ aux_sym_10858 g r, aux_sym_8626 (aux_sym_8744 T) = (aux_sym_822 (aux_sym_358 T)).map ofReal := fun g r T h => by
    rw [(a.l.aux_sym_8447 g r T h).2.2.1]
    exact ((a.l.aux_sym_1008 g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1
  refine Matrix.map_injective ofReal_injective ?_
  dsimp only
  rw [← e _ _ _ (aux_mem_lem_1202 j T m), complex_eq_lem_635 a j T m, aux_eq_zero_lem_678, aux_eq_zero_lem_1666 ofReal_zero]
  exact congrArg _ (funext fun i => e _ _ _ (m i))
end AuxNs5875.B
