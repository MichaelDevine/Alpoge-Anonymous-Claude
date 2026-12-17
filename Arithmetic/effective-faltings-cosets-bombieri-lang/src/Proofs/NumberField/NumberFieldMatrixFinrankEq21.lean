import Proofs.NumberField.NumberFieldMatrixDet23
import Proofs.NumberField.NumberFieldAlgHom3
import Proofs.NumberField.NumberFieldPolyMatrixEq6
import Proofs.NumberField.NumberFieldMatrixFinset2
import Proofs.Scheme.SchemeNumberFieldMatrixEq6
import Proofs.NumberField.NumberFieldMatrixDetEq7
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix15

open aux_sym_4781.AuxNs326
namespace AuxNs4304.AuxNs2639

open AuxNs237 Finset Module

variable {n : ℕ} {K : intermediateFieldDef_13} {β : Basis (Fin n) ℚ K}

theorem eq_of_finset_lem_366 {s g k q d : ℕ} {f : Fin (s + 1) → ℤ} {Z : Finset (aux_sym_5890 f)} {κ : Fin n →
    aux_sym_5890 f}
    {L : Finset (AuxNs5020 n g k f)} (h : ∀ x ∈ L, ∀ y ∈ L, ∀ A : SchemeStruct7 K,
      AuxNs5676 (x.2.2.aux_decl_158 β) A →
      (auxDef_104 Z κ q d x y ↔ AuxNs5676 (y.2.2.aux_decl_158 β) A)) (A : SchemeStruct7 K) :
    ((∃ x ∈ L, AuxNs5676 (x.2.2.aux_decl_158 β) A) → ∃ w ∈ finsetDef_373 Z κ q d L, AuxNs5676 (w.aux_decl_158 β) A) ∧
      ∀ w ∈ finsetDef_373 Z κ q d L, ∀ w' ∈ finsetDef_373 Z κ q d L, AuxNs5676 (w.aux_decl_158 β) A →
        AuxNs5676 (w'.aux_decl_158 β) A → w = w' := by
  classical
  simp only [finsetDef_373, mem_image, mem_filter]
  refine ⟨fun ⟨x, hx⟩ => ?_, ?_⟩
  · obtain ⟨y, hy, least⟩ :=
      exists_min_image {x ∈ L | AuxNs5676 (x.2.2.aux_decl_158 β) A} (·.2.2.auxDef_281) ⟨x, mem_filter.2 hx⟩
    rw [mem_filter] at hy
    exact ⟨_, ⟨y, ⟨hy.1, fun z hz l => least z (mem_filter.2 ⟨hz, (h y hy.1 z hz A hy.2).1 l⟩)⟩,
      rfl⟩, hy.2⟩
  · rintro _ ⟨x, ⟨hx, p⟩, rfl⟩ _ ⟨y, ⟨hy, p'⟩, rfl⟩ a b
    exact AuxNs2861.aux_injective_lem_381 ((p y hy ((h x hx y hy A a).2 b)).antisymm
      (p' x hx ((h y hy x hx A b).2 a)))

variable [NumberField K] {T : Fin n → Matrix (Fin n) (Fin n) ℤ} {δ : Fin n → ℚ}

theorem eq_of_sum_lem_34 (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (auxDef_281 β δ))
    {b g ν q d k H : ℕ} {Q : ℕ → ℕ} {D W : ℕ → ℕ → ℕ} (complete : numberFieldFinrankDef_7 (fun _ => b + n) D)
    (aux_sym_3124 : numberFieldFinrankDef_71 (fun _ => b + n) Q W) (hg : g ≤ b) (hν : detSumDef_2 T δ b = ν)
      (hq : Q ν = q) (q₀ : q ≠ 0)
    (nine : 9 ∣ q) (hd : D ν q = d) (hk : q * q * (auxDef_4401 g q d).factorial = k)
    (hH : W ν k + 2 * aux_sym_608 g k ^ 2 = H) {out}
      (eq : finsetDef_200 (finsetIUnionDef_3 T δ g k q d H (auxDef_13322 T H)) = out) :
    (∀ w ∈ out, ∃ A : SchemeStruct7 K, auxDef_10826 A = g ∧ aux_decl_507 b (auxDef_281 β δ) A ∧
      AuxNs5676 (w.aux_decl_158 β) A) ∧ ∀ A : SchemeStruct7 K,
      (auxDef_10826 A = g → aux_decl_507 b (auxDef_281 β δ) A → ∃ w ∈ out, AuxNs5676 (w.aux_decl_158 β) A) ∧
        ∀ w ∈ out, ∀ w' ∈ out, AuxNs5676 (w.aux_decl_158 β) A → AuxNs5676 (w'.aux_decl_158 β) A → w = w' := by
  have k₀ : k ≠ 0 := hk ▸ by positivity
  replace nine : 9 ∣ k := hk ▸ (nine.mul_right _).mul_right _
  obtain ⟨s, f, κ, ζ, φ, real, hκ, short, root, e⟩ := ring_hom_eq_of_sum_lem (δ := δ) (q := q) table k₀
    (le_add_self.trans hH.le) (of_number_field_matrix_lem table H) d
  obtain rfl := e.symm.trans eq
  obtain ⟨sound, all⟩ :=
    mem_of_ring_hom_prime_lem (g := g) (ζ := ζ) table δ₀ int k₀ nine hk.dvd (hν ▸ aux_mem_lem_477 table)
    (fun p _ ι l => (norm_eq_of_ring_hom_prime_lem_2 table δ₀ int p ι (hν.trans_lt l)).2) real hκ short
  have deg : finrank ℚ K ≤ min (b + n) ν := by
    rw [finrank_eq_card_basis β, Fintype.card_fin, ← hν, detSumDef_2]
    omega
  have aux_sym_8326 := (aux_le_lem_7196 table).trans hν.le
  have above {A : SchemeStruct7 K} (good : aux_decl_507 b (auxDef_281 β δ) A) : auxDef_3244 (b + n) ν A :=
    ⟨good.1.trans le_self_add,
    fun w E l => good.2 w E (norm_eq_of_ring_hom_prime_lem_2 table δ₀ int _ E.e (hν.trans_lt l)).1⟩
  have aux_sym_7810 (x) (hx : x ∈ aux_sym_10824 g k κ q T δ H (auxDef_13322 T H) ζ) :
    ∃ (c : _) (A : SchemeStruct7 K), x.AuxNs6 φ β c ∧
      c.AuxNs91 K ν ∧ c.AuxNs3805 (φ ζ) q (auxDef_4401 g q d) ∧ c.AuxNs566 A ∧ auxDef_10826 A = g ∧
        aux_decl_507 b (auxDef_281 β δ) A :=
    have ⟨c, aux_sym_10975, valid, two, three, deep⟩ := sound x hx
    have ⟨A, dim, h_step_31642, _⟩ := valid.aux_lem_18434
    ⟨c, A, aux_sym_10975, valid, deep, h_step_31642, dim, dim.trans_le hg,
      (norm_iff_lem_7 int valid nine h_step_31642).1 ⟨two, three⟩⟩
  have key := eq_of_finset_lem_366 (β := β) (Z := aux_decl_108 f (auxDef_13322 T H)) (κ := κ) (q := q)
    (d := d) fun x hx y hy A p => by
    obtain ⟨c, A₀, aux_sym_10975, valid, deep, a, -, good⟩ := aux_sym_7810 x hx
    obtain ⟨c', B₀, aux_sym_8054, valid', h_step_7661, a', -⟩ := aux_sym_7810 y hy
    have i := aux_sym_10975.2.2 A₀ a
    have i' := aux_sym_8054.2.2 B₀ a'
    exact (real.aux_iff_lem_1879 hκ aux_sym_10975 aux_sym_8054).trans ⟨fun l =>
      (i'.aux_lem_7345 (aux_lem_8728 K _ _ _ _ _ _ _ _ _ _ _ _ _ valid
      valid' deep h_step_7661 a a' l)).aux_lem_7345 (p.aux_lem_19266 i), fun p' =>
        hd ▸ complete K ν _ _ _ _ _ _ _ _ _ _ _ _ _
        deg aux_sym_8326 (hg.trans le_self_add) (above good) valid valid' deep h_step_7661 a a'
          ((p'.aux_lem_7345 (i.aux_lem_19266 p)).aux_lem_19266 i')⟩
  refine ⟨fun w hw => ?_, fun A => ⟨fun dim good => (key A).1 ?_, (key A).2⟩⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
    obtain ⟨c, A, aux_sym_10975, -, -, a, dim, good⟩ := aux_sym_7810 x (mem_filter.1 hx).1
    exact ⟨A, dim, good, aux_sym_10975.2.2 A a⟩
  · subst dim hq
    obtain ⟨m, c, valid, small, a, deep⟩ :=
      aux_sym_3124 K ν A k _ _ (hν ▸ Nat.le_add_left 2 _) deg aux_sym_8326 (above good) k₀
      hk.dvd root
    have le := le_self_add.trans hH.le
    obtain ⟨two, three⟩ := (norm_iff_lem_7 int valid nine a).2 good.2
    exact (all m c valid two three deep ⟨small.1.trans le, fun z hz => (small.2 z hz).imp fun P r =>
      ⟨r.1, r.2.1.trans le, fun i => (r.2.2.1 i).trans le, r.2.2.2⟩⟩).imp fun x r => ⟨r.1, r.2 A a⟩

theorem aux_lem_7508 : numberFieldMatrixSumDef_4 := by
  intro e C h K _ n β T table δ b δ₀ int
  have s (ν) : AuxNs1695 (b + n) ν (auxDef_5756 (b + n) ν (auxDef_1357 e C (b + n))) :=
    aux_sym_10555 (aux_lem_26885 h) (aux_lem_14773 e) le_rfl
  have key (g) (hg : g ∈ range (b + 1)) :=
    eq_of_sum_lem_34 table δ₀ int (aux_lem_24111 s).aux_lem_19559 (aux_lem_31632 s)
    (mem_range_succ_iff.1 hg) rfl rfl (Nat.factorial_ne_zero _) (aux_lem_29918 _ _) rfl rfl rfl
      rfl
  simp only [finsetDef_97, finsetIUnionDef_2, mem_biUnion]
  refine ⟨fun x ⟨g, hg, hx⟩ => ((key g hg).1 x hx).imp fun _ => And.right, fun A good => ?_,
    fun x ⟨g, hg, hx⟩ y ⟨g', hg', hy⟩ A B a b i => ?_⟩
  · have hg := mem_range_succ_iff.2 good.1
    exact (((key _ hg).2 A).1 rfl good).imp fun x r => ⟨⟨_, hg, r.1⟩, r.2⟩
  · obtain ⟨A₀, rfl, -, p⟩ := (key g hg).1 x hx
    obtain ⟨B₀, dim, -, p'⟩ := (key g' hg').1 y hy
    obtain rfl :=
      ((p.aux_lem_19266 a).aux_lem_552.trans (i.aux_lem_552.trans (b.aux_lem_19266 p').aux_lem_552)).trans dim
    exact ((key _ hg).2 A).2 x hx y hy a (b.aux_lem_7345 i)

end AuxNs4304.AuxNs2639
