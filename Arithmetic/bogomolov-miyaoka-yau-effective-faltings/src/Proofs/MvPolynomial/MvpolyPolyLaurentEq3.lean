import Proofs.MvPolynomial.MvpolyPolyLaurent5
import Proofs.Polynomial.PolyLaurentRingHomExists

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs4165
open AuxNs3968 (AuxStruct209 AuxNs2916)
open AuxNs5282 (aux_decl_124 AuxNs923 AuxNs3650 aux_sym_8060 shift poly_of_complex_lem_3 poly_eq_of_complex_lem_7)

private lemma laurent_eq_of_subalgebra_lem_2 {R : Type} [CommRing R] (S : Subalgebra R R⸨X⸩) (r : R) (y : S) :
    ((r • y : S) : R⸨X⸩) = r • (y : R⸨X⸩) := by
  ext n
  simp [Algebra.smul_def, HahnSeries.algebraMap_apply']

private lemma sum_eq_lem_552 (pl : aux_decl_999) {R : Type} [CommRing R] {g m : ℕ} {C : AuxStruct209 R g} (hC : C.AuxNs91)
    {p : ℕ → R} (hp : aux_decl_954 C p) (a : Fin m → R) : aux_sym_42 p (shift C m a) = p m + ∑ j, a j * p j := by
  obtain ⟨⟨χ, hχ⟩, hf, -⟩ := (pl R g C hC).2 p hp
  have hmem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hs : shift C m a = ((⟨C.f m, hmem m⟩ + ∑ j, a j • ⟨C.f j, hmem j⟩ : C.ring) : R⸨X⸩) := by
    simp only [shift, Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, laurent_eq_of_subalgebra_lem_2]
  rw [hs, ← hχ, map_add, map_sum]
  simp only [map_smul]
  simp only [hχ, hf, smul_eq_mul]

private lemma finset_prod_iff_of_complex_lem {n : ℕ} (x : Fin n → ℂ) : Function.Injective x ↔
    ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), (x q.1 - x q.2) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_ne_zero, Prod.forall]
  exact ⟨fun h a b hab => h.ne hab, fun h a b hab => by_contra fun aux_sym_8036 => h a b aux_sym_8036 hab⟩

private lemma complex_exists_lem_11 (e : AuxStruct306) (sp : AuxNs2341) {g n k : ℕ} {M : aux_sym_126 ℂ g n} (hM : M.AuxNs91)
    (hinj : Function.Injective M.val) (hg : 2 * g + 2 ≤ k) : ∃ a' : Fin (k + 1) → ℤ,
      Function.Injective fun i => aux_sym_42 (M.val i) (shift M.toAuxStruct209 (k + 1) fun j => (a' j : ℂ)) := by
  let L : Fin n → Fin n → MvPolynomial (Fin (k + 1)) ℂ := fun i j =>
    MvPolynomial.C (M.val i (k + 1) - M.val j (k + 1)) +
      ∑ l : Fin (k + 1), MvPolynomial.C (M.val i l - M.val j l) * MvPolynomial.X l
  have hL : ∀ x i j, MvPolynomial.eval x (L i j) =
      (M.val i (k + 1) - M.val j (k + 1)) + ∑ l : Fin (k + 1), (M.val i l - M.val j l) * x l := by
    intro x i j
    simp [L]
  have aux_sym_1515 : ∀ (x : Fin (k + 1) → ℂ) i,
      aux_sym_42 (M.val i) (shift M.toAuxStruct209 (k + 1) x) = M.val i (k + 1) + ∑ l, x l * M.val i l :=
    fun x i => sum_eq_lem_552 e.points hM.1 (hM.2 i) x
  have aux_sym_8036 : ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), L q.1 q.2 ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    rintro ⟨i, j⟩ hq aux_sym_6647
    have hij : i ≠ j := (Finset.mem_filter.1 hq).2
    have h0 : M.val i (k + 1) - M.val j (k + 1) = 0 := by
      have := hL 0 i j
      simp only [aux_sym_6647, map_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at this
      exact this.symm
    have hl : ∀ l : Fin (k + 1), M.val i l = M.val j l := by
      intro l
      have := hL (Pi.single l 1) i j
      simp only [aux_sym_6647, map_zero, h0, zero_add, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
      exact (sub_eq_zero.1 this.symm)
    have hp := (e.points ℂ g M.toAuxStruct209 hM.1).2
    obtain ⟨χ, hχ⟩ := (hp _ (hM.2 i)).1
    obtain ⟨χ', hχ'⟩ := (hp _ (hM.2 j)).1
    have hf := (hp _ (hM.2 i)).2.1
    have hf' := (hp _ (hM.2 j)).2.1
    have h_step_50644 : χ = χ' := (sp g k M.toAuxStruct209 hM.1 hg).1 χ χ' fun l y hy => by
      rw [hχ, hχ', hy, hf, hf']
      exact hl ⟨l, by omega⟩
    refine hij (hinj (funext fun l => ?_))
    have hmem : M.f l ∈ M.ring := Algebra.subset_adjoin ⟨l, rfl⟩
    rw [← hf, ← hf']
    exact (hχ ⟨_, hmem⟩).symm.trans ((congrArg (fun χ₀ => χ₀ ⟨_, hmem⟩) h_step_50644).trans (hχ' ⟨_, hmem⟩))
  obtain ⟨a', ha'⟩ := AuxNs5282.mvpoly_complex_ne_zero_lem_33 aux_sym_8036
  refine ⟨a', (finset_prod_iff_of_complex_lem _).2 ?_⟩
  rw [MvPolynomial.eval_prod] at ha'
  convert ha' using 2 with q
  rw [hL, aux_sym_1515, aux_sym_1515, add_sub_add_comm, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)

theorem aux_lem_19890 : auxDef_644 := by
  intro e aux_sym_8806 aux_sym_3724 sp aux_sym_1573 g n k d R _ _ _ _ M hM hS hinj hg hd
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have aux_sym_2202 : ∀ i (ρ : R →+* ℂ), aux_decl_954 (M.toAuxStruct209.map ρ) (ρ ∘ M.val i) ∧
      ∀ y, aux_sym_42 (ρ ∘ M.val i) (y.map ρ) = ρ (aux_sym_42 (M.val i) y) :=
    fun i ρ => ((e.points R g M.toAuxStruct209 hM.1).2 _ (hM.2 i)).2.2.2.2.1 ℂ ρ
  have hV : ∀ ρ : R →+* ℂ, (M.map ρ).AuxNs91 :=
    fun ρ => ⟨((e.fld_1119 g R M.toAuxStruct209 hM.1).2.2.2.2 ℂ ρ).1, fun i => (aux_sym_2202 i ρ).1⟩
  have h_step_45126 : ∀ (ρ : R →+* ℂ) (m : ℕ) (b : Fin m → ℤ),
      shift (M.map ρ).toAuxStruct209 m (fun j => (b j : ℂ)) = (shift M.toAuxStruct209 m fun j => (b j : R)).map ρ := by
    intro ρ m b
    show shift (M.toAuxStruct209.map ρ) m _ = _
    rw [← AuxNs5282.aux_sym_10422]
    simp only [map_intCast]
  have h_step_709 : ∀ (ρ : R →+* ℂ) (m : ℕ) (b : Fin m → ℤ) i,
      aux_sym_42 ((M.map ρ).val i) (shift (M.map ρ).toAuxStruct209 m (fun j => (b j : ℂ))) =
        ρ (aux_sym_42 (M.val i) (shift M.toAuxStruct209 m fun j => (b j : R))) := by
    intro ρ m b i
    rw [h_step_45126]
    exact (aux_sym_2202 i ρ).2 _
  obtain ⟨ι, hι⟩ := AuxNs5282.ring_hom_complex_exists_lem_4 R
  have h_step_3536 : Function.Injective (M.map ι).val := fun i j h => hinj (funext fun l => hι (congrFun h l))
  obtain ⟨a', ha'⟩ := complex_exists_lem_11 (k := k) e sp (hV ι) h_step_3536 (by omega)
  obtain ⟨Q, h_step_17208, hQ⟩ := aux_sym_1573 g n k d (M.map ι) (fun j => (a' j : ℂ)) (hV ι) hg hd
  obtain ⟨a, ha⟩ := AuxNs5282.mvpoly_complex_ne_zero_lem_33 h_step_17208
  have h_step_6774 : ∀ ρ : R →+* ℂ, ∃ w : AuxNs3673 k d n,
      complexDef_658 (M.map ρ) (fun j => (a j : ℂ)) (fun j => (a' j : ℂ)) w ∧
      (∀ v, complexDef_658 (M.map ρ) (fun j => (a j : ℂ)) (fun j => (a' j : ℂ)) v → v = w) ∧
      ∀ i, (w.1.F (w.2 i).1).IsRoot (w.2 i).2 := by
    intro ρ
    obtain ⟨w, h_step_17848, h_step_47148, hw₁, hw₂, hw₃, hw⟩ := aux_sym_3724 g n k d Unit ⊤ (M.map ρ).aux_sym_7455 (fun _ => M.map ρ) (fun _ j => (a j : ℂ))
      (fun _ j => (a' j : ℂ)) hk hg' hd (fun _ => ⟨hV ρ, rfl⟩) (fun _ => Algebra.mem_top)
      (fun _ => Algebra.mem_top) (fun _ => Algebra.mem_top)
    exact ⟨w (), ((hw ()).1 _).2 rfl, fun v aux_sym_6589 => ((hw ()).1 v).1 aux_sym_6589, fun i => ((hw ()).2.2 i).1⟩
  obtain ⟨c, hc, H⟩ := e.aux_sym_6295 g k d hk hd
  obtain ⟨φ, hφ, h_step_32964⟩ := e.fld_1119.aux_lem_3381 hM.1 hg' fun j => (a j : R)
  obtain ⟨f, hf, hfm⟩ := e.fld_1119.aux_lem_3381 hM.1 (hg'.trans k.le_succ) fun j => (a' j : R)
  obtain ⟨aux_sym_2158, D, hD⟩ := H R M.toAuxStruct209 φ.1 f.1 hM.1 φ.2 f.2 h_step_32964 hfm
  obtain ⟨hsep, h_step_14216⟩ := AuxNs5282.poly_ring_hom_iff_lem D d
  obtain ⟨Θ, hΘ⟩ := aux_sym_8806 k hk
  obtain ⟨T, hT⟩ : ∃ T : Fin n → R, T = fun i => aux_sym_42 (M.val i) (shift M.toAuxStruct209 k fun j => (a j : R)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Fin n → R, Y = fun i => aux_sym_42 (M.val i) (shift M.toAuxStruct209 (k + 1) fun j => (a' j : R)) :=
    ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : R, h = hsep * (∏ i, MvPolynomial.aeval (fun o : Option (AuxStruct7 k) => o.elim (T i) aux_sym_2158) Θ) *
      (∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), (T q.1 - T q.2)) *
      ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), (Y q.1 - Y q.2) := ⟨_, rfl⟩
  have key : ∀ (ρ : R →+* ℂ) (u : AuxNs3673 k d n), complexDef_658 (M.map ρ) (fun j => (a j : ℂ)) (fun j => (a' j : ℂ)) u →
      (ρ h ≠ 0 ↔ (aux_decl_332 u.1.2).Separable ∧ (∀ i, (u.1.F (u.2 i).1).Separable) ∧
        Function.Injective (fun i => (u.2 i).1) ∧ Function.Injective (fun i => (u.2 i).2)) := by
    intro ρ u hu
    have hfst : (fun i => (u.2 i).1) = fun i => ρ (T i) := funext fun i => by
      rw [hu.2 i, hT]
      exact h_step_709 ρ k a i
    have hsnd : (fun i => (u.2 i).2) = fun i => ρ (Y i) := funext fun i => by
      rw [hu.2 i, hY]
      exact h_step_709 ρ (k + 1) a' i
    obtain ⟨φ', hφ', h_step_9369⟩ := e.fld_1119.aux_lem_3381 (hV ρ).1 hg' fun j => (a j : ℂ)
    obtain ⟨f', hf', h_step_43917⟩ := e.fld_1119.aux_lem_3381 (hV ρ).1 (hg'.trans k.le_succ) fun j => (a' j : ℂ)
    have aux_sym_7039 := hu.1 φ' f' hφ' hf'
    obtain ⟨v, aux_sym_6589, h_step_45439, h_step_50115⟩ := hD ρ φ' f' (by rw [hφ', h_step_45126, hφ]) (by rw [hf', h_step_45126, hf])
    have hA := e.aux_sym_4016.1 g _ (hV ρ).1
    have h1 : u.1.1 = ρ ∘ aux_sym_2158 :=
      ((e.fld_1465 _ g k φ' f' hA hk h_step_9369 h_step_43917).2.1.unique aux_sym_7039.2.2.1 aux_sym_6589.2.2.1).trans h_step_45439
    have h2 : aux_decl_332 u.1.2 = aux_decl_332 v.2 := (e.aux_sym_7593 _ g k φ' f' hA hk h_step_9369 h_step_43917).1.unique
      ⟨poly_of_complex_lem_3 _, aux_sym_7039.2.2.2⟩ ⟨poly_of_complex_lem_3 _, aux_sym_6589.2.2.2⟩
    have hs : (aux_decl_332 u.1.2).Separable ↔ ρ hsep ≠ 0 := by
      rw [h2]
      exact h_step_14216 ρ c _ (Int.cast_ne_zero.2 hc) (poly_of_complex_lem_3 _) (poly_eq_of_complex_lem_7 _) h_step_50115
    have hθ : (∀ i, (u.1.F (u.2 i).1).Separable) ↔
        ∏ i, ρ (MvPolynomial.aeval (fun o : Option (AuxStruct7 k) => o.elim (T i) aux_sym_2158) Θ) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      refine forall_congr' fun i => ?_
      have h_step_771 : ρ (MvPolynomial.aeval (fun o : Option (AuxStruct7 k) => o.elim (T i) aux_sym_2158) Θ) =
          MvPolynomial.aeval (fun o : Option (AuxStruct7 k) => o.elim (ρ (T i)) (ρ ∘ aux_sym_2158)) Θ := by
        refine (MvPolynomial.comp_aeval_apply _ ρ.toIntAlgHom Θ).trans (congrArg (MvPolynomial.aeval · Θ) ?_)
        funext o
        cases o <;> rfl
      rw [← hΘ d u.1 (u.2 i).1, congrFun hfst i, h1, h_step_771]
      simp
    rw [hfst, hsnd, finset_prod_iff_of_complex_lem, finset_prod_iff_of_complex_lem, hs, hθ, hh]
    simp only [map_mul, map_prod, map_sub, mul_ne_zero_iff, and_assoc]
  have h_step_49950 : ι h ≠ 0 := by
    obtain ⟨w, hw, -, -⟩ := h_step_6774 ι
    have h_step_52168 := (hQ (fun j => (a j : ℂ)) w ha hw).2.2 ⟨hS ℂ ι hι, h_step_3536⟩
    have hY' : (fun i => (w.2 i).2) = fun i =>
        aux_sym_42 ((M.map ι).val i) (shift (M.map ι).toAuxStruct209 (k + 1) fun j => (a' j : ℂ)) :=
      funext fun i => by rw [hw.2 i]
    exact (key ι w hw).2 ⟨h_step_52168.1.2, fun i => (h_step_52168.2.1 i).2.1, h_step_52168.2.2, hY' ▸ ha'⟩
  refine ⟨a, a', h, fun h0 => h_step_49950 (by rw [h0, map_zero]), fun ρ u hρ hu => ?_⟩
  obtain ⟨hs, hF, h1, h2⟩ := (key ρ u hu).1 hρ
  obtain ⟨w, -, hwu, aux_sym_5102⟩ := h_step_6774 ρ
  obtain rfl := hwu u hu
  obtain ⟨φ', hφ', h_step_9369⟩ := e.fld_1119.aux_lem_3381 (hV ρ).1 hg' fun j => (a j : ℂ)
  obtain ⟨f', hf', -⟩ := e.fld_1119.aux_lem_3381 (hV ρ).1 (hg'.trans k.le_succ) fun j => (a' j : ℂ)
  have aux_sym_7039 := hu.1 φ' f' hφ' hf'
  have hA := e.aux_sym_4016.1 g _ (hV ρ).1
  exact ⟨⟨(e.aux_sym_2261 _ g k d φ' f' u.1 hA hk aux_sym_7039).2.1 hs, fun i => ⟨mem_univ _, hF i, aux_sym_5102 i⟩, h1⟩, h2⟩

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs4165
