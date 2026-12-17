import Proofs.MvPolynomial.MvpolyMatrixComplexNeZero4
import Proofs.MvPolynomial.MvpolyMatrixComplexEq22
import Proofs.MvPolynomial.MvpolyMatrixSubfieldEq
import Proofs.MvPolynomial.MvpolyMatrixSubfieldNeZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_604
open aux_sym_9078 Matrix MvPolynomial AuxNs893
open aux_sym_3620 (aux_sym_6058 E AuxNs6792 AuxNs781 Le aux_sym_302 aux_sym_10407 aux_le_lem_6896 aux_le_lem_9176 aux_eq_lem_9873)
open aux_sym_9078.aux_sym_3096 (aux_sym_4958)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

attribute [local irreducible] aux_sym_2832.co aux_sym_3620.E
theorem aux_lem_15213 (G : AuxStruct184) (l : aux_sym_3875) (k : aux_sym_6675) (b : aux_sym_10213) (aux_sym_1573 : AuxNs4987) (p1 : aux_sym_3096.aux_sym_918) (fx : aux_sym_3620.aux_sym_4831) (bl' : aux_sym_4553) (up : AuxStruct134) (al : subfieldComplexDef_7)
    (low : auxDef_9967) : aux_sym_4376 := by
  intro g r j M M' e R ω V L aux_sym_1733 L' h_step_21805 aux_sym_3308 h_step_33566 hj a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 eq a7 sV aux_sym_3480 aux_sym_403
  classical
  have hM := L'.good.aux_sym_5190.1
  obtain ⟨⟨𝒯, aux_sym_1403⟩, -⟩ := b.aux_sym_4840 g r M _ _ L.good
  obtain ⟨⟨h_step_49226, h_step_24076⟩, -⟩ := b.aux_sym_4840 (g * j) (r * j) M' _ _ (h_step_21805 j le_rfl).good
  have aux_sym_9404 := b.aux_sym_9596 g r M' _ _ L'.good
  obtain ⟨π, hπ⟩ := (bl' g r j M').1
  obtain ⟨ι, hι⟩ := (bl' g r j M).2 M' hM aux_sym_3308
  obtain ⟨aux_sym_7789, c₀, I, ind, hf⟩ := aux_decl_33 G aux_sym_1403 sV aux_sym_3480
  choose f f1 f2 aux_sym_2616 using hf
  choose y₀ f2 using f2
  obtain ⟨h1, h2⟩ := prod_of_finset_lem_7 (d := e) Finset.univ (f := fun c y => f c fun o => o.elim (y₀ c none) y) fun c _ => ⟨by
    convert (f1 c).aux_sym_60 fun o => o.elim (Sum.inl (y₀ c none)) Sum.inr using 3
    ext o; cases o <;> rfl, fun i => y₀ c (some i), by convert f2 c using 2; ext o; cases o <;> rfl⟩
  obtain ⟨T₀, t₀⟩ := sV.2.1
  have sub := aux_sym_2832.aux_sym_220.aux_sym_840 sV.1
  have ex : ∃ n, ∃ 𝔩 τ, aux_sym_5787 𝔩 τ ∧ V ⊆ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔩 τ) ∧ aux_sym_5355 𝔩 τ = n := by
    obtain ⟨𝔭, -, hp⟩ := (l.fld_1691 g r).2.1
    exact ⟨_, 𝔭, T₀, (hp _ (sub t₀)).1.aux_sym_9307 l, fun y hy => aux_mem_lem_2483 _ ((hp _ (sub t₀)).2.1.ge (sub hy)), rfl⟩
  obtain ⟨𝔩, τ₀, n1, aux_sym_6544, aux_sym_1186⟩ := Nat.find_spec ex
  obtain ⟨s, hs⟩ := ((G.f.fld_560 _ _ _ _).1 V sV.1).1
  obtain ⟨_, _, K, -, aux_sym_5555, aux_sym_3657, -, -, aux_sym_7150⟩ := subfield_complex_mem_of_finset_lem_2 s
  obtain ⟨A1, A2, aux_sym_8971, aux_sym_705, aux_sym_8648⟩ := aux_sym_4 h_step_33566 (μ := aux_sym_255 (Fintype.card (aux_sym_3063 g r M)) e) (by omega) a1 (aux_sym_7789.trans aux_sym_6438) aux_sym_6135 a2 a3
  obtain ⟨aux_sym_6010, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := aux_sym_403 (aux_sym_255 (Fintype.card (aux_sym_3063 g r M)) e + j * aux_sym_3558 M V) (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans A2)
  have h_step_18508 := h_step_33566.mono a7
  have u : ∀ {x} (i : ℕ), x ≤ R → x ≤ E i ω := fun i h => (h.trans a7).trans (aux_le_lem_6896 i ω)
  have aux_sym_10729 := aux_sym_6050 (h_step_18508.E 1) (u 1 aux_sym_6438)
  have aux_sym_7296 := aux_sym_6050 (h_step_18508.E 1) (u 1 aux_sym_1912)
  obtain ⟨C1, aux_sym_2246, aux_sym_6164⟩ := aux_sym_10119 ((h_step_18508.E 1).E 1) ((u 1 a1).trans (aux_le_lem_6896 1 _)) ((u 1 (aux_sym_7789.trans aux_sym_6438)).trans (aux_le_lem_6896 1 _))
    ((u 1 aux_sym_6135).trans (aux_le_lem_6896 1 _))
  have aux_sym_10153 : E 1 R ≤ E 1 (E 1 (E 1 ω)) := aux_sym_3620.aux_le_lem_7464 1 ((u 1 le_rfl).trans (aux_le_lem_6896 1 _))
  have aux_sym_3048 := AuxNs893.A.aux_sym_3433 (AuxNs893.A.aux_sym_1960 fx aux_sym_1403 sV (ω := ω + 2) (by omega) (AuxNs893.A.AuxNs6861.mono aux_sym_3480 (by omega)))
    (aux_sym_6050 h_step_18508 (aux_sym_6438.trans a7)).1
  choose! Φ h_step_7997 h_step_48764 using fun W (h : W ∈ aux_sym_7014.toFinset.filter fun W => aux_sym_3724 M' W + aux_sym_3558 M' W < (j * aux_sym_5355 𝔩 τ₀ : ℕ)) =>
    have o := aux_sym_7014.mem_toFinset.1 (Finset.mem_filter.1 h).1
    elim aux_sym_1573 G.f.fld_1575 p1 (((h_step_18508.E 1).E 1).E 1) hM aux_sym_9404 (eq.mono ((aux_le_lem_6896 1 R).trans aux_sym_10153)) (A1.trans aux_sym_10153) hπ hι (c₀ := c₀) (I := I) aux_sym_3048
      (AuxNs893.A.aux_sym_3433 (AuxNs893.A.aux_sym_1960 fx h_step_24076 o.1 (ω := ω + 2) (by omega) (AuxNs893.A.AuxNs6861.mono (aux_sym_2634 W o) (by omega)))
        (aux_sym_6050 h_step_18508 (aux_sym_1912.trans a7)).1) aux_sym_10729.2.1 aux_sym_10729.2.2 aux_sym_7296.2.2 C1 aux_sym_2246 aux_sym_6164 K fun p hp hW hi => by
      have x1 := low g r j M M' V K c₀ I _ p L aux_sym_1733 L' h_step_21805 aux_sym_3308 sV aux_sym_3657 aux_sym_5555 (of_complex_lem_416 (Subfield.closure_le.2 aux_sym_7150) hs)
        (fun h_step_24355 τ x y => aux_sym_1186.le.trans (Nat.find_min' ex ⟨h_step_24355, τ, x, y, rfl⟩)) hp hi
      have aux_sym_9368 := aux_lem_26632 G l (h_step_21805 j le_rfl) (aux_sym_2832.aux_sym_220.aux_sym_840 o.1.1) hW
      have aux_sym_9616 := (Finset.mem_filter.1 h).2
      omega
  obtain ⟨aux_sym_11010, aux_sym_7854⟩ := prod_of_finset_lem_7 _ h_step_7997
  have D1 := aux_sym_4206 ((((h_step_18508.E 1).E 1).E 1).E 2) (aux_le_lem_6896 2 _) (c := (aux_sym_7014.toFinset.filter
      fun W => aux_sym_3724 M' W + aux_sym_3558 M' W < (j * aux_sym_5355 𝔩 τ₀ : ℕ)).card) (by
      rw [aux_eq_lem_9873, aux_eq_lem_9873, aux_eq_lem_9873]
      exact (((Finset.card_filter_le _ _).trans (Set.ncard_eq_toFinset_card _ aux_sym_7014).ge).trans aux_sym_619).trans (aux_le_lem_6896 _ _))
    (n := Fintype.card (aux_sym_3063 g r M)) (by rw [aux_eq_lem_9873, aux_eq_lem_9873, aux_eq_lem_9873]; exact u _ aux_sym_6438) (e := e) (by rw [aux_eq_lem_9873, aux_eq_lem_9873, aux_eq_lem_9873]; exact u _ a2)
  rw [show E 1 (E 2 (E 1 (E 1 (E 1 ω)))) = E 6 ω by rw [aux_eq_lem_9873, aux_eq_lem_9873, aux_eq_lem_9873, aux_eq_lem_9873]] at D1
  generalize Finset.card _ * (_ * E 2 _) = D at aux_sym_11010 D1
  by_contra hn
  obtain ⟨p, x1, aux_sym_9368, aux_sym_9616⟩ := aux_decl_49 G l k b bl' al L L' h_step_21805 hι n1 aux_sym_6544 K (y := fun T i => F.aux_sym_138 (co M) c₀ T (I i))
    (ok := fun T => co M T c₀ ≠ 0 ∧ ∏ c, f c (fun o => o.elim (y₀ c none) fun i => F.aux_sym_138 (co M) c₀ T (I i)) ≠ 0)
    (fun φ aux_sym_2778 y2 => by
      obtain ⟨h_step_28263, aux_sym_9215⟩ := prod_of_finset_lem_7 (d := Fintype.card (aux_sym_3063 g r M) * e + D) Finset.univ
        (f := fun c : Bool => cond c (fun y => ∏ c, f c fun o => o.elim (y₀ c none) y) φ) fun c _ => by
          cases c
          exacts [⟨aux_sym_2778.mono (Nat.le_add_left _ _), y2⟩, ⟨h1.mono (Nat.le_add_right _ _), h2⟩]
      simp only [Fintype.prod_bool, cond_true, cond_false, Finset.card_univ, Fintype.card_bool] at h_step_28263 aux_sym_9215
      obtain ⟨Θ, t1, t2⟩ := (h_step_28263.aux_sym_60 fun i => Sum.inr (I i)).hom c₀
      obtain ⟨T, h_step_20990, h_step_31393, h_step_34923⟩ := ind _ _ h_step_28263 aux_sym_9215
      by_contra hc
      refine hn ⟨Θ, ⟨⟨_, D1, t1⟩, fun _ => trivial⟩, ⟨T, h_step_20990, fun z => h_step_34923 ((t2 _).1 z h_step_31393)⟩, fun W aux_sym_3055 aux_sym_2416 aux_sym_9490 T' aux_sym_4648 =>
        by_contra fun z => hc ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490, Θ, _, t1, ⟨T', aux_sym_4648, z⟩, fun T z => ?_⟩⟩
      obtain ⟨aux_sym_1323, aux_sym_1492⟩ := Classical.not_imp.1 ((t2 _).not.1 z)
      exact ⟨⟨aux_sym_1323, left_ne_zero_of_mul aux_sym_1492⟩, right_ne_zero_of_mul aux_sym_1492⟩) j le_rfl _ aux_sym_11010 aux_sym_7854
  have aux_sym_7331 := aux_sym_187 aux_sym_1573 G.f.fld_1575 p1 (h_step_33566.E 1) hM aux_sym_9404 (eq.mono (aux_le_lem_6896 1 R)) A1 hπ hι (al.1 g r M M' L L' aux_sym_3308) f1 (fun c => y₀ c none)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ aux_sym_7789))) _) A2 aux_sym_8971 aux_sym_705 aux_sym_8648
    fun i => ⟨sub (x1 i).1, (x1 i).2.2.1, fun c => ⟨aux_sym_2616 c _ (x1 i).1 (x1 i).2.2.1,
      Finset.prod_ne_zero_iff.1 (x1 i).2.2.2 c (Finset.mem_univ c)⟩⟩
  rw [aux_eq_lem_9873] at aux_sym_7331
  obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_sym_325 G k b (h_step_21805 j le_rfl) K aux_sym_6010 aux_sym_7331
  have aux_sym_4648 := up g r j 𝔩 τ₀ p n1 fun i => (x1 i).2.1
  have h_step_39768 : W ∈ aux_sym_7014.toFinset.filter fun W => aux_sym_3724 M' W + aux_sym_3558 M' W < (j * aux_sym_5355 𝔩 τ₀ : ℕ) :=
    Finset.mem_filter.2 ⟨aux_sym_7014.mem_toFinset.2 aux_sym_3055, by
      rw [Nat.mul_succ] at aux_sym_9616
      generalize j * aux_sym_3558 M V = a at *
      generalize j * aux_sym_5355 𝔩 τ₀ = c at *
      omega⟩
  exact aux_sym_9368 (Finset.prod_eq_zero h_step_39768 (h_step_48764 W h_step_39768 p (fun i => ⟨(x1 i).1, (x1 i).2.2.1⟩) aux_sym_2416))
end aux_sym_2832.aux_sym_604
