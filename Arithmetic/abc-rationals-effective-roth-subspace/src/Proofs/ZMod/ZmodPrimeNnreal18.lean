import Proofs.Metric.ZmodPrimeDist9
import Proofs.Measure.MeasureMatrixZmodEq

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

namespace AuxNs1867
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} {η : ℝ} {l : ℝ≥0} {n : ℕ}

theorem aux_decl_713 (h : aux_sym_1256.aux_sym_5591 p η l) (L : AuxNs896 D η l) (i : Fin n) :
    AuxStruct273 (fun A : aux_sym_1797 → ZMod (p ^ n) => aux_sym_2232 η l • (L.G (n - i)).up n A) ∧
      Le (fun A : aux_sym_1797 → ZMod (p ^ n) => aux_sym_2232 η l • (L.G (n - i)).up n A) fun A => aux_sym_2232 η l • aux_sym_9505 W A := by
  obtain ⟨aux_sym_2841, -, le, -⟩ := aux_sym_8606.zmod_lt_lem_8 h (L.good (n - i)) (Nat.sub_le n i)
  exact ⟨⟨fun g E hE => by rw [smul_comm, aux_sym_2841.eqv g E hE], fun E hE => (aux_sym_2841.aux_sym_3123 E hE).smul _⟩, le.smul _⟩

theorem aux_lem_17913 (h : aux_sym_1256.aux_sym_5591 p η l) (L : AuxNs896 D η l) : Eqv (aux_sym_1233 L n) := fun g E hE => by
  rw [aux_sym_1233, aux_sym_1233, eq_of_finset_lem_52]
  exact aux_eq_lem_11186 fun i _ => (aux_decl_713 h L i).1.eqv g _ (((aux_iff_lem_1763 (E := fun i ω => E ω i)).1 hE).1 i)

theorem aux_lem_31116 (h : aux_sym_1256.aux_sym_5591 p η l) (L : AuxNs896 D η l) : Le (aux_sym_1233 L n) fun E => aux_sym_2232 η l • aux_sym_9505 W E :=
    fun E E' hE => by
  have aux_sym_1882 : AuxNs2909 fun ω (i : Fin n) => (E ω i, E' ω i) :=
    aux_sym_1069.aux_lem_17925 hE (Equiv.arrowProdEquivProdArrow _ _ _).symm
  obtain ⟨aux_sym_4795, ind⟩ := (aux_iff_lem_1763 (E := fun i ω => (E ω i, E' ω i))).1 aux_sym_1882
  have one := fun i => aux_sym_3104.1 (aux_sym_4795 i)
  have aux_sym_864 := fun i => AuxNs1721.shift (one i).1 (one i).2.2 (AuxNs1721.aux_lem_22342 (fun ω => E' ω i))
  beta_reduce
  rw [eq_of_finset_lem_384 (W := W) (e := fun i ω => E' ω i) (aux_sym_3104.1 hE).2.1 Finset.univ (Z := E')
    fun ω ω' => by simp [funext_iff]]
  have split : ∀ A : aux_sym_1797 → Fin n → ZMod (p ^ n), (∀ i, AuxNs2909 (fun ω => A ω i) ∧ Indep (fun ω => A ω i) (fun ω => E' ω i) ∧
      auxDef_10189 (fun ω => A ω i) fun ω => (E ω i, E' ω i)) →
      aux_sym_1233 L n A ⊞₂ aux_sym_2232 η l • aux_sym_4518 Finset.univ (fun i => aux_sym_9505 W fun ω => E' ω i) =
        aux_sym_4518 Finset.univ fun i : Fin n => aux_sym_2232 η l • (L.G (n - i)).up n (fun ω => A ω i) ⊞₂ aux_sym_2232 η l • aux_sym_9505 W fun ω => E' ω i :=
    fun A hA => by
    have hx := fun i => (aux_decl_713 h L i).1.eqv.aux_sym_35 (hA i).1
    have hV := fun i => aux_sym_9660 (W := W) (one i).2.1.1
    refine finset_eq_of_nnreal_lem_10 ind (fun i => ⟨(aux_decl_713 h L i).1.aux_sym_3123 _ (hA i).1, (hx i).mono (hA i).2.2⟩)
      (fun i => ⟨aux_lem_13361 (one i).2.1.1, (hV i).mono (AuxNs1721.aux_sym_2975 _ _)⟩) (fun i => ?_) _
    exact (aux_eq_lem_716 (hA i).2.1 ((aux_decl_713 h L i).1.aux_sym_3123 _ (hA i).1) (hx i) (hV i)).2 (aux_lem_13361 (one i).2.1.1)
  rw [split (fun ω => E ω + E' ω) fun i => ⟨(aux_sym_864 i).1, (aux_sym_864 i).2, fun _ _ e => by
      simp only [Prod.mk.injEq] at e; simp only [Pi.add_apply, e.1, e.2]⟩,
    split E fun i => ⟨(one i).1, (one i).2.2, AuxNs1721.aux_sym_10186 _ _⟩]
  exact aux_eq_lem_11186 fun i _ => eq_of_nnreal_lem_301 (aux_decl_713 h L i).1.eqv (aux_decl_713 h L i).2 (one i).1 (one i).2.2 id

end AuxNs1867

theorem aux_lem_7343 : AuxNs1867 := by
  intro p _ _ W _ n l θ R t J η D L q _ ch I _ h _ _ hI E hE hind
  have names : auxDef_10189 (fun ω (i : Fin n) => ch.X i ω) (aux_sym_9859 I) := fun ω ω' e => funext fun i => by
    have := congrFun e ⟨ch.name i, hI i i.2⟩
    show ((ω (ch.name i) : ℕ) : ZMod (q i)) = ((ω' (ch.name i) : ℕ) : ZMod (q i))
    rw [show ω (ch.name i) = ω' (ch.name i) from this]
  refine (dist_eq_zero.2 ?_).le
  exact eq_of_nnreal_lem_301 (AuxNs1867.aux_lem_17913 h L) (AuxNs1867.aux_lem_31116 h L) hE (hind.mono (AuxNs1721.aux_lem_22342 E) names)
    fun z i => (((z i).val : ℤ) : ZMod (p ^ n))

end aux_sym_5167.E.AuxNs6906
