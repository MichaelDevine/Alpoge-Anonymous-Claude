import Proofs.MvPolynomial.MvpolyPolyRingHom91
import Proofs.IntermediateField.IntermediateFieldMatrixDetLe9
import Proofs.Matrix.MatrixDetFinrank22
import Proofs.Matrix.MatrixDetSubmoduleEq37
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly152
import Proofs.Matrix.MatrixDetSubmoduleEq46

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.M.aux_sym_8725
open aux_sym_6671 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64 Matrix aux_sym_4729.K aux_sym_4729.AuxNs924 aux_sym_6671.aux_sym_9823.aux_sym_10149
open AuxNs6498 (aux_sym_10430 AuxNs104 aux_sym_3395 aux_sym_79)
open scoped Classical

theorem aux_decl_877 {s : Sc} {n b i : ℕ} (w : List (aux_sym_5046 n ℚ)) (h : ∀ α ∈ w, AuxNs4330 b α) [K.aux_sym_2733 s n i] [K.aux_sym_2733 s b i] [K.aux_sym_2733 s w.length i] : AuxNs4330 (s.aux_sym_326 (i + 7)) w.prod := by
  let A : aux_sym_5046 n ℚ → aux_sym_5046 n ℤ := fun α => if AuxNs4330 b α then of fun x y => ((b.factorial : ℚ) * α x y).num else 0
  have a : ∀ α, AuxNs4330 b α → aux_sym_3395 (A α) = (b.factorial : ℚ) • α := fun α u => Matrix.ext fun x y => by
    simp only [A, if_pos u]
    exact Rat.coe_int_num_of_den_eq_one (aux_eq_lem_4685 (u x y))
  have c := W.aux_sym_5122 (A := A) (H := b.factorial * (b + 1)) (fun α x y => by
    by_cases u : AuxNs4330 b α
    · have e : (A α x y : ℚ) = b.factorial * α x y := congrFun (congrFun (a α u) x) y
      have := (AuxNs366.aux_sym_1298 b _ (aux_lem_24355 (u x y))).1
      rw [Complex.norm_ratCast] at this
      have : |α x y| ≤ b + 1 := by exact_mod_cast this
      have : |(A α x y : ℚ)| ≤ b.factorial * (b + 1) := by rw [e, abs_mul, Nat.abs_cast]; gcongr
      exact_mod_cast this
    · simp only [A, if_neg u]
      exact abs_zero.trans_le (by positivity)) w
  have e : ∀ w : List (aux_sym_5046 n ℚ), (∀ α ∈ w, AuxNs4330 b α) → aux_sym_3395 (w.map A).prod = ((b.factorial ^ w.length : ℕ) : ℚ) • w.prod := fun w h => by
    induction w with
    | nil => simpa using aux_sym_1308
    | cons α w k =>
      rw [List.map_cons, List.prod_cons, List.prod_cons, aux_eq_lem_7136, a α (h α List.mem_cons_self), k fun β u => h β (List.mem_cons_of_mem _ u),
        smul_mul_smul_comm, List.length_cons, pow_succ', Nat.cast_mul]
  intro x y
  have q : w.prod x y = ((w.map A).prod x y : ℚ) * (((b.factorial ^ w.length : ℕ) : ℤ) : ℚ)⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ (by positivity)).2 ((mul_comm _ _).trans (congrFun (congrFun (e w h) x) y).symm)
  have t := K.P.aux_sym_105 (k := 2) (s.aux_sym_8675 (i + 6))
  rw [q]
  refine aux_sym_8505 (aux_lem_24486 (aux_lem_17504 ((c x y).trans ?_) (by omega)) (aux_lem_4805 (aux_lem_17504 ?_ (by omega))) t) (s.aux_sym_212 _ 4)
  · exact_mod_cast K.aux_sym_5 s ((n * (b.factorial * (b + 1)) + 1) ^ w.length) (i + 6)
  · exact (Nat.abs_cast _).trans_le (Int.ofNat_le.2 (K.aux_sym_5 s _ (i + 6)))

theorem aux_lem_1216 (aux_sym_2616 : aux_sym_2902.aux_sym_10335) (aux_sym_1168 : aux_sym_3000.aux_sym_10087) (aux_sym_9054 : submonoidPrimeDef) {F : ℕ → ℕ} {S : aux_sym_10109} (G : AuxStruct114 F) (ch : AuxNs5295 F) (aux_sym_1427 : auxDef_5151 F S) (aux_sym_3939 : AuxNs3461 F) (tor : auxDef_11570 F)
    (aux_sym_8017 : aux_sym_4453 F) (aux_sym_7758 : primeDef_67 F) (aux_sym_3555 : auxDef_12687 F) : auxDef_13972 (aux_sym_8270 F) S := by
  intro D M T o m R z 𝔱 ρ aux_sym_4713
  obtain ⟨sd, -, lv, ms, -⟩ := z.sz
  have B := sd.1
  have := G.aux_sym_78 B
  have nR : D.n ≤ R := sd.2.1.1
  obtain ⟨x, aux_sym_3843, xs⟩ := (aux_sym_1427 R T D D o 1 M m z).2 _ (aux_sym_1168 D _ 𝔱 aux_sym_4713.1.1).1 sd.2.2
  rw [aux_lem_7875] at aux_sym_3843
  refine ⟨x, aux_sym_3843, aux_sym_2741.up xs (G.aux_sym_4537 1), fun d aux_sym_2682 f fx dg h => ?_⟩
  obtain ⟨r, w, hr, -, aux_sym_4399, t, u⟩ := AuxNs3461.ex aux_sym_3939 (aux_lem_18178 (tor D _ 𝔱 M R (aux_sym_5292.aux_sym_8675 aux_sym_4713 sd) lv.1 lv.2.2) (aux_lem_13102 (aux_sym_8017 D 𝔱 ρ M R sd aux_sym_4713 lv))) (F R)
  choose δ t using fun σ => t _ (AuxNs693.X.aux_lem_7743 ρ σ)
  replace u : ∀ σ, δ σ ∈ ρ.H w.V r M σ := fun σ => by
    simpa using (u σ).2 w.lt 1 1 1 (δ σ) (Nat.coprime_one_left r) (aux_lem_3587 one_pos) (mul_one 1) (.one_left _) (by simpa using t σ)
  have aux_sym_5807 : ∀ g, g ∈ m.Γ ↔ ∃ γ ∈ D.aux_sym_5807 M, o.mat g = aux_sym_3395 γ.1 := fun g => by simpa using z.is.aux_sym_5807 g
  have aux_sym_1850 : ∀ g, o.mat g⁻¹ * o.mat g = 1 := fun g => by rw [← map_mul, inv_mul_cancel, map_one]
  let E := {g | Commute (o.mat g) (aux_sym_3395 ρ.ω) ∧ AuxNs4330 (F (F (F (F R)))) (o.mat g) ∧ AuxNs4330 (F (F (F (F R)))) (o.mat g⁻¹)}
  have e1 : ∀ g, Commute (o.mat g) (aux_sym_3395 ρ.ω) → AuxNs4330 (F (F (F R))) (o.mat g) → g ∈ E := fun g c q =>
    ⟨c, aux_lem_33514 q, G.aux_lem_18589 q (aux_sym_1850 g) ((Fintype.card_fin _).trans_le (by omega))⟩
  have e2 : ∀ γ ∈ D.aux_sym_5807 M, aux_sym_4990 (F R) γ → ∀ g, o.mat g = aux_sym_3395 γ.1 → g ∈ E ∩ m.Γ := fun γ a c g e => ⟨e1 g (e ▸ (aux_eq_lem_7136 ..).symm.trans
    ((congrArg aux_sym_3395 (aux_eq_lem_8355 aux_sym_2616 lv.2.1 a ρ.aux_sym_5619.2.1)).trans (aux_eq_lem_7136 ..))) (e ▸ aux_lem_33514 fun i j => aux_lem_17504 (c i j).1 (by omega)), (aux_sym_5807 g).2 ⟨γ, a, e⟩⟩
  have l : m.Γ ≤ .closure (E ∩ m.Γ) := fun g a => by
    obtain ⟨γ, a, e⟩ := (aux_sym_5807 g).1 a
    obtain ⟨g', a', e'⟩ : ∃ g' ∈ Subgroup.closure (E ∩ m.Γ), o.mat g' = aux_sym_3395 γ.1 := by
      have := ((aux_sym_3555 D R sd).2.2 M lv.1 lv.2.2).1 a
      clear a e
      induction this using Subgroup.closure_induction with
      | mem γ a => exact ((o.inj.2 _).2 ⟨1, AuxNs64.P.aux_lem_11085 a.1⟩).imp fun g e => ⟨Subgroup.subset_closure (e2 γ a.1 a.2 g e), e⟩
      | one => exact ⟨1, one_mem _, (map_one _).trans aux_sym_1308.symm⟩
      | mul _ _ _ _ p q => exact p.elim fun a p => q.elim fun c q => ⟨_, mul_mem p.1 q.1, by rw [map_mul, p.2, q.2, ← aux_eq_lem_7136]; rfl⟩
      | inv γ _ p => exact p.elim fun a p => ⟨_, inv_mem p.1, left_inv_eq_right_inv (p.2 ▸ aux_sym_1850 a) (by rw [← aux_eq_lem_7136, γ.mul_inv, aux_sym_1308])⟩
    exact o.inj.1 (e'.trans e.symm) ▸ a'
  have z' := AuxStruct101.up z (R' := F (F (F (F R))))
  have k := ch T m (F (F (F (F (F R))))) (aux_sym_67.up ms.1) E x (aux_sym_2741.aux_sym_138 xs) (e2 1 (one_mem _) (fun i j => by
      simp only [inv_one, Units.val_one, one_apply, and_self]; split_ifs <;> simp; omega) 1 ((map_one _).trans aux_sym_1308.symm)).1
    (fun g a => ⟨⟨(Commute.units_inv_left (u := o.mat.toHomUnits g) a.1 :), a.2.2, (inv_inv g).symm ▸ a.2.1⟩,
      (aux_sym_1427 _ T D D o 1 M m z').1 D 1 M m g _ z' a.2.1 (by simp)⟩) l d (by omega) f fx dg fun w a c => h _ (by
      have : K.aux_sym_2733 (aux_sym_6872 G B) D.n 6 := ⟨nR.trans ((aux_sym_6872 G B).up (i := 0))⟩
      have : K.aux_sym_2733 (aux_sym_6872 G B) (F (F (F (F R)))) 6 := ⟨(aux_sym_6872 G B).up (i := 4)⟩
      have : K.aux_sym_2733 (aux_sym_6872 G B) (w.map o.mat).length 6 := ⟨(List.length_map _).trans_le a⟩
      rw [map_list_prod]
      exact aux_lem_33514 (aux_decl_877 (s := aux_sym_6872 G B) _ (List.forall_mem_map.2 fun g e => (c g e).2.1)) (G.aux_sym_4537 13)) (by
      rw [map_list_prod]
      exact Commute.list_prod_left _ _ (List.forall_mem_map.2 fun g e => (c g e).1))
  have v : ∀ y, T.ev y f = 0 ↔ T.ev (o.sec (o.pr y)) f = 0 := fun y => by
    obtain ⟨s, e⟩ := aux_sym_7638.aux_lem_7137 o y
    conv_lhs => rw [e, aux_sym_7638.aux_sym_92 dg, mul_eq_zero, or_iff_right (pow_ne_zero _ s.ne_zero)]
  refine aux_lem_25856 fun y => (v y).2 (aux_sym_9054 D 𝔱 ρ M r w δ _ aux_sym_4713.1 lv.1 lv.2.1 hr t (aux_sym_7638.aux_lem_27299 o dg) (fun τ a γ c => ?_) _ (aux_sym_7638.aux_mem_lem_2020 o y))
  obtain ⟨g, a', rfl⟩ : ∃ g ∈ Subgroup.closure E, o.mat g = τ := by
    induction a using Submonoid.closure_induction with
    | mem _ a =>
      obtain ⟨σ, rfl⟩ := a
      obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨r, (u σ).1⟩
      refine ⟨g, Subgroup.subset_closure (e1 g ?_ ?_), e⟩ <;> rw [e]
      exacts [(u σ).2.2.1, aux_sym_7758 D _ 𝔱 (F (F R)) r w M _ _ (aux_sym_3305.up (aux_sym_5292.aux_sym_8675 aux_sym_4713 sd)) hr aux_sym_4399 (u σ).1 (t σ)]
    | one => exact ⟨1, one_mem _, map_one _⟩
    | mul _ _ _ _ p q => exact p.elim fun a p => q.elim fun c q => ⟨_, mul_mem p.1 q.1, by rw [map_mul, p.2, q.2]⟩
  obtain ⟨g', e⟩ := (o.inj.2 _).2 ⟨1, AuxNs64.P.aux_lem_11085 c⟩
  have := (v _).1 (k _ (mul_mem a' (Subgroup.closure_mono Set.inter_subset_left (l ((aux_sym_5807 g').2 ⟨γ, c, e⟩)))))
  rwa [mul_smul, o.eqv, o.eqv, aux_sym_3843, e, aux_eq_lem_14840] at this

end aux_sym_4729.M.aux_sym_8725
