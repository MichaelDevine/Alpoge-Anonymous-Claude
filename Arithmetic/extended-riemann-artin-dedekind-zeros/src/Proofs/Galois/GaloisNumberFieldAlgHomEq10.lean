module

public import Proofs.Galois.GaloisNumberFieldAlgHom29
public import Proofs.Galois.GaloisNumberField8
public import Proofs.Measure.MeasureZmodNnrealLe
public import Proofs.Measure.MeasureGaloisNumberFieldLe134
public import Proofs.Measure.MeasureGaloisNumberField36
public import Proofs.NumberField.NumberFieldZmodFinset
public import Proofs.Measure.MeasureFilterDistEqZero3

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_10207.AuxNs316.AuxNs6126
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_10207.AuxNs316 aux_sym_10207.AuxNs316.AuxNs4043

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eq_of_finset_lem_264 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type} {s : Finset σ} {u v : σ → X}
    (h : ∀ i ∈ s, u i = v i) : aux_sym_4518 s u = aux_sym_4518 s v := by
  unfold aux_sym_4518
  rw [List.map_congr_left fun j hj => h j (Finset.mem_toList.mp hj)]

theorem eq_zero_of_finset_lem_20 {w : AuxNs1686 L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (hu : ∀ i ∈ s, (u i).aux_sym_181 = 0) : (aux_sym_4518 s u).aux_sym_181 = 0 := by
  unfold aux_sym_4518
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).aux_sym_181 = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).aux_sym_181 = 0 := by
    intro l hl
    induction l with
    | nil =>
      show (0 : w.W.M.F).aux_sym_181 = 0
      rw [← aux_sym_10020.nnreal_eq_zero_lem_2 (0 : w.W.M.F), aux_sym_6440.aux_sym_1080]
      simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [aux_sym_6440.aux_eq_lem_2289, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem finset_eq_lem_5 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {K : Set X} (hK : AuxNs938 K)
    (n : ℕ) (u : ℕ → X) (hu : ∀ j < n, u j ∈ K) :
    (aux_sym_4518 Finset.univ fun i : Fin n => u i) = aux_sym_4518 (Finset.range n) u := by
  classical
  let v : ℕ → X := fun j => if j < n then u j else 0
  have aux_sym_6589 : ∀ j, v j ∈ K := fun j => by
    by_cases h : j < n
    · simp only [v, if_pos h]; exact hu j h
    · simp only [v, if_neg h]; exact hK.zero
  have h1 : (aux_sym_4518 Finset.univ fun i : Fin n => u i) = aux_sym_4518 Finset.univ fun i : Fin n => v (Fin.val i) :=
    eq_of_finset_lem_264 fun i _ => by simp only [v, if_pos i.2]
  have h2 := aux_sym_9833.finset_eq_lem_154 hK v aux_sym_6589 (Fin.val : Fin n → ℕ) (Finset.univ : Finset (Fin n))
    fun i _ j _ h => Fin.ext h
  have h3 : (Finset.univ : Finset (Fin n)).image Fin.val = Finset.range n := by
    ext j
    constructor
    · intro h
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_range.2 i.2
    · intro h
      exact Finset.mem_image.2 ⟨⟨j, Finset.mem_range.1 h⟩, Finset.mem_univ _, rfl⟩
  rw [h1, h2, h3]
  exact eq_of_finset_lem_264 fun j hj => by simp only [v, if_pos (Finset.mem_range.1 hj)]

end aux_sym_10207.AuxNs316.AuxNs6126

namespace aux_sym_10207.AuxNs316.AuxNs4043
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_10207.AuxNs316 aux_sym_10207.AuxNs316.AuxNs6126

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_finset_le_of_alg_hom_lem (c : ℕ) (w : AuxNs1686 L) (cp : FinsetStruct w.toExt) (p₀ : aux_sym_360 L)
    (S : AuxNs2966 w.toAuxStruct6 cp p₀) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5829 : ℕ → (L ≃ₐ[ℚ] L)) (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) (m : ℕ)
    (C : AuxNs6553 g m G.n aux_sym_5829 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (aux_sym_2847 : ℕ) (B : ℝ) (ℛ : AuxNs205 w sc aux_sym_2847 B) :
    1 ≤ m → m ≤ sc.n → AlgHomLogCardStruct w G c (AuxStruct286.depth sc m) g p₀ aux_sym_5829 → (∀ r ≤ G.n, AuxNs5212 w sc aux_sym_2847 B m (C.aux_sym_8338 r)) →
    (∀ k < G.n, aux_sym_7570 w sc m (G.aux_sym_10933 k) ∧ aux_sym_7570 w sc m (G.M k)) → 0 < G.n →
    ∀ aux_sym_9292 : aux_sym_1797 → aux_sym_8728 w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (aux_sym_9292 = G.R ∨ ∃ j < G.N, aux_sym_9292 = G.aux_sym_491 j) →
    ∀ γ γ₀ : auxDef_4947, (∀ k < G.n, aux_decl_574 γ (G.X k) = w.auxDef_6287 1 (G.X k) fun o => G.finsetDef_11 k * w.algHomDef_175 1 aux_sym_9292 o) →
    (∀ k < G.n, aux_sym_297 (fun o => w.algHomDef_175 1 (aux_decl_574 γ₀ (w.auxDef_6287 1 (G.X k) fun o => G.finsetDef_11 k * w.algHomDef_175 1 aux_sym_9292 o)) o ≠
      G.small (w.algHomDef_175 1 aux_sym_9292) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ)) →
      dist (S.aux_sym_344 (g.β.toNNReal • aux_sym_4518 (Finset.range G.n) fun j =>
          ℛ.aux_sym_3555 (C.aux_sym_8338 (G.n - j)) (G.aux_sym_10933 j) (aux_decl_574 γ₀ (aux_decl_574 γ (G.X j)))))
        (S.aux_sym_344 (g.β.toNNReal • finsetDef_205 ℛ G C.aux_sym_8338 G.aux_sym_10933 (G.small (auxDef_9061 w 1 aux_sym_9292)) 0)) ≤ g.β * (20 * sc.e) := by
  classical
  intro hm1 hmn hF hT hA hnpos aux_sym_9292 h_step_37551 γ γ₀ hγ h_step_41139
  have h_step_31216 : ∀ k : Fin G.n, AuxNs5212 w sc aux_sym_2847 B m (C.aux_sym_8338 (G.n - k)) := fun k => hT _ (Nat.sub_le _ _)
  have aux_sym_1012 : ∀ k : Fin G.n, aux_sym_7570 w sc m (G.aux_sym_10933 k) := fun k => (hA k k.2).1
  have aux_sym_1538 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.card_le_lem_2
  have hcard : (Fintype.card (Fin G.n) : ℝ) ≤ sc.T := by
    rw [Fintype.card_fin]
    have h := hF.card_le
    have hT' : (AuxStruct286.depth sc m).T = sc.T := rfl
    rw [hT'] at h
    have aux_sym_1930 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
    nlinarith
  have h_step_22776 : AuxNs2909 fun o (k : Fin G.n) => G.X k o := by
    have h0 := G.aux_sym_4795.comp (aux_lem_30302 (AddMonoidHom.fst _ _) Prod.fst_surjective)
    exact h0
  have aux_sym_8118 : AuxNs2909 fun o (k : Fin G.n) => aux_decl_574 γ₀ (aux_decl_574 γ (G.X k)) o := (h_step_22776.aux_decl_574 γ).aux_decl_574 γ₀
  have aux_sym_3777 : AuxNs2909 fun o (k : Fin G.n) => zmodDef_268 (w.aux_decl_33 1) (G.aux_sym_10933 k) (G.small (auxDef_9061 w 1 aux_sym_9292) k o) :=
    aux_lem_10571 w G aux_sym_9292 h_step_37551 1
  obtain ⟨hu1, hI1⟩ := (aux_iff_lem_1763 (E := fun k : Fin G.n => aux_decl_574 γ₀ (aux_decl_574 γ (G.X k)))).1 aux_sym_8118
  obtain ⟨hu2, hI2⟩ := (aux_iff_lem_1763
    (E := fun (k : Fin G.n) o => zmodDef_268 (w.aux_decl_33 1) (G.aux_sym_10933 k) (G.small (auxDef_9061 w 1 aux_sym_9292) k o))).1 aux_sym_3777
  have aux_sym_10342 := ℛ.fld_2934 m (fun k : Fin G.n => C.aux_sym_8338 (G.n - k)) (fun k => G.aux_sym_10933 k)
    (fun k => aux_decl_574 γ₀ (aux_decl_574 γ (G.X k))) (fun _ => 1) hcard h_step_31216 aux_sym_1012 hu1 (fun _ => le_rfl)
  have aux_sym_7983 := ℛ.fld_2934 m (fun k : Fin G.n => C.aux_sym_8338 (G.n - k)) (fun k => G.aux_sym_10933 k)
    (fun (k : Fin G.n) o => zmodDef_268 (w.aux_decl_33 1) (G.aux_sym_10933 k) (G.small (auxDef_9061 w 1 aux_sym_9292) k o)) (fun _ => 1) hcard h_step_31216 aux_sym_1012 hu2
    (fun _ => le_rfl)
  have hω : w.AuxStruct101 sc.ω := hF.aux_sym_7415.2.2.1.2.1
  have aux_sym_10160 : (1 : ℝ) ≤ w.aux_sym_9065 := aux_sym_1538.trans w.card_le_lem_138
  have hc : w.aux_sym_9065 ≤ sc.T := by
    have h_step_42554 : w.aux_sym_9065 ^ 10 ≤ sc.T := hF.aux_sym_7415.2.2.2
    have : w.aux_sym_9065 ≤ w.aux_sym_9065 ^ 10 := le_self_pow₀ aux_sym_10160 (by norm_num)
    linarith
  have htop : auxDef_9061 w 1 aux_sym_9292 = w.algHomDef_175 1 aux_sym_9292 := by
    funext o
    show ((1 : ℤ) : 𝓞 L) * _ = _
    rw [Int.cast_one, one_mul]
  have hu : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos G.e
  have h_step_29830 : ∀ α : Fin G.n, aux_sym_297 (fun o => w.algHomDef_175 1 (aux_decl_574 γ₀ (aux_decl_574 γ (G.X α))) o ≠
      w.algHomDef_175 1 (fun o => zmodDef_268 (w.aux_decl_33 1) (G.aux_sym_10933 α) (G.small (auxDef_9061 w 1 aux_sym_9292) α o)) o) ≤ (AuxStruct286.depth sc m).τ / 2 := by
    intro α
    have hiv : w.algHomDef_175 1 (fun o => zmodDef_268 (w.aux_decl_33 1) (G.aux_sym_10933 α) (G.small (auxDef_9061 w 1 aux_sym_9292) α o)) =
        G.small (w.algHomDef_175 1 aux_sym_9292) α := by
      funext o
      show aux_sym_1850 (w.aux_decl_33 1) (zmodDef_268 (w.aux_decl_33 1) (G.aux_sym_10933 α) (G.small (auxDef_9061 w 1 aux_sym_9292) α o)) = _
      rw [htop, AuxNs6046.NumberFieldZmodNs3.aux_lem_434 G _ α.2 o, aux_eq_lem_2846 (w.aux_decl_33 1)]
    show aux_sym_297 (fun o => w.algHomDef_175 1 (aux_decl_574 γ₀ (aux_decl_574 γ (G.X α))) o ≠
      w.algHomDef_175 1 (fun o => zmodDef_268 (w.aux_decl_33 1) (G.aux_sym_10933 α) (G.small (auxDef_9061 w 1 aux_sym_9292) α o)) o) ≤ sc.τ / 2
    rw [hγ α α.2, hiv]
    refine (h_step_41139 α α.2).trans ?_
    have h_step_4407 : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ sc.τ * G.u := (div_le_iff₀ hu).1 hF.fld_1346
    rw [div_le_iff₀ hu]
    have aux_sym_1930 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
    nlinarith [mul_nonneg aux_sym_1930 (le_trans zero_le_one aux_sym_1538)]
  have aux_sym_1041 : ∀ P ∈ (AuxStruct286.depth sc m).ω.S, ∃ E : Fin G.n × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ (AuxStruct286.depth sc m).n),
      w.algHomZmodDef_5 P (AuxStruct286.depth sc m).n ((AuxStruct286.depth sc m).τ / 4) E fun α => w.algHomDef_175 1 (aux_decl_574 γ₀ (aux_decl_574 γ (G.X α))) := by
    intro P hP
    have h_step_32314 : P ∈ w.aux_sym_5458 := hω hP
    have hQR : (0 : ℝ) < (G.aux_sym_447 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.aux_sym_447)
    have h_step_27067 : (G.aux_sym_447 : ℝ) ≤ (G.B₀ : ℝ) := by
      have hB := G.fld_2301
      have h4 : (1 : ℝ) ≤ w.aux_sym_9065 ^ 4 * G.aux_sym_2665 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ aux_sym_10160) G.fld_2980
      have hS : (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ) : ℝ) = (G.aux_sym_447 : ℝ) := rfl
      rw [hS] at hB
      nlinarith
    have hh := hF.aux_sym_1041 P hP
    have h_step_43576 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ (AuxStruct286.depth sc m).n := by positivity
    have hX : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (AuxStruct286.depth sc m).n / (G.aux_sym_447 : ℝ) ≤ sc.τ / 32 := by
      have e1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (AuxStruct286.depth sc m).n / (G.aux_sym_447 : ℝ) =
          4 * ((G.n : ℝ) + 1) * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (AuxStruct286.depth sc m).n / (G.aux_sym_447 : ℝ)) := by
        ring
      rw [e1] at hh
      have hx0 : 0 ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (AuxStruct286.depth sc m).n / (G.aux_sym_447 : ℝ) := by positivity
      have aux_sym_1930 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
      have hτ' : (AuxStruct286.depth sc m).τ = sc.τ := rfl
      rw [hτ'] at hh
      nlinarith
    have h_step_55255 : (P : ℕ) ^ (AuxStruct286.depth sc m).n ≤ G.B₀ := by
      have : ((P : ℕ) : ℝ) ^ (AuxStruct286.depth sc m).n ≤ (G.aux_sym_447 : ℝ) := by
        have h' : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (AuxStruct286.depth sc m).n ≤ sc.τ / 32 * G.aux_sym_447 :=
          (div_le_iff₀ hQR).1 hX
        have hτ1 : sc.τ ≤ 1 := by
          have hT : (0 : ℝ) < sc.T := by linarith [sc.aux_sym_5686]
          have h_step_14050 : sc.e / sc.T ≤ 1 := by
            rw [div_le_one hT]
            have : sc.e ≤ 1 / sc.T := sc.aux_sym_2272
            have : 1 / sc.T ≤ 1 := by rw [div_le_one hT]; linarith [sc.aux_sym_5686]
            linarith [sc.aux_sym_5686]
          exact sc.fld_2523.trans (pow_le_one₀ (div_nonneg sc.aux_sym_1729.le hT.le) h_step_14050)
        nlinarith
      exact_mod_cast this.trans h_step_27067
    have hBN : ∀ α : Fin G.n, G.B₀ ≤ G.aux_sym_10933 α := fun α => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
    obtain ⟨E, hE⟩ := w.alg_hom_zmod_exists_lem_4 h_step_32314 (AuxStruct286.depth sc m).n (q := fun α : Fin G.n => G.aux_sym_10933 α) G.B₀ h_step_55255 hBN
      (fun α => aux_decl_574 γ₀ (aux_decl_574 γ (G.X α))) aux_sym_8118
    have h_step_1806 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (AuxStruct286.depth sc m).n : ℕ) : ℝ) / (G.B₀ : ℝ) ≤
        (AuxStruct286.depth sc m).τ / 4 := by
      push_cast
      have hB0 : (0 : ℝ) < G.B₀ := hQR.trans_le h_step_27067
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (AuxStruct286.depth sc m).n / (G.B₀ : ℝ)
          ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (AuxStruct286.depth sc m).n / (G.aux_sym_447 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hQR h_step_27067
        _ ≤ sc.τ / 32 := hX
        _ ≤ sc.τ / 4 := by linarith [sc.aux_sym_3445]
    exact ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans h_step_1806⟩
  have hdist := aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs6522.aux_le_lem_87 w aux_sym_10342 aux_sym_7983 hω hc h_step_29830 aux_sym_1041
  ·
    haveI : w.W.IsDense := w.toAuxStruct6.toExt.aux_lem_6289
    obtain ⟨K1, hK1, h_step_35617, -⟩ := aux_mem_lem_1470 (W := w.W) hI1
      (x := fun k : Fin G.n => ℛ.aux_sym_3555 (C.aux_sym_8338 (G.n - k)) (G.aux_sym_10933 k) (aux_decl_574 γ₀ (aux_decl_574 γ (G.X k))))
      fun k => ⟨ℛ.aux_sym_3123 _ (h_step_31216 k) (aux_sym_1012 k) (hu1 k), ℛ.fix _ (h_step_31216 k) (aux_sym_1012 k) (hu1 k)⟩
    obtain ⟨K2, hK2, h_step_8116, -⟩ := aux_mem_lem_1470 (W := w.W) hI2
      (x := fun k : Fin G.n => ℛ.aux_sym_3555 (C.aux_sym_8338 (G.n - k)) (G.aux_sym_10933 k)
        fun o => zmodDef_268 (w.aux_decl_33 1) (G.aux_sym_10933 k) (G.small (auxDef_9061 w 1 aux_sym_9292) k o))
      fun k => ⟨ℛ.aux_sym_3123 _ (h_step_31216 k) (aux_sym_1012 k) (hu2 k), ℛ.fix _ (h_step_31216 k) (aux_sym_1012 k) (hu2 k)⟩
    have hb1 : (aux_sym_4518 Finset.univ fun k : Fin G.n =>
        ((fun _ => (1 : ℝ≥0)) k) • ℛ.aux_sym_3555 (C.aux_sym_8338 (G.n - k)) (G.aux_sym_10933 k) (aux_decl_574 γ₀ (aux_decl_574 γ (G.X k)))) =
        aux_sym_4518 (Finset.range G.n) fun j => ℛ.aux_sym_3555 (C.aux_sym_8338 (G.n - j)) (G.aux_sym_10933 j) (aux_decl_574 γ₀ (aux_decl_574 γ (G.X j))) := by
      rw [eq_of_finset_lem_264 fun k _ => one_smul ℝ≥0 _]
      exact finset_eq_lem_5 hK1 G.n
        (fun j => ℛ.aux_sym_3555 (C.aux_sym_8338 (G.n - j)) (G.aux_sym_10933 j) (aux_decl_574 γ₀ (aux_decl_574 γ (G.X j)))) fun j hj => h_step_35617 ⟨j, hj⟩
    have hb2 : (aux_sym_4518 Finset.univ fun k : Fin G.n =>
        ((fun _ => (1 : ℝ≥0)) k) • ℛ.aux_sym_3555 (C.aux_sym_8338 (G.n - k)) (G.aux_sym_10933 k)
          fun o => zmodDef_268 (w.aux_decl_33 1) (G.aux_sym_10933 k) (G.small (auxDef_9061 w 1 aux_sym_9292) k o)) =
        finsetDef_205 ℛ G C.aux_sym_8338 G.aux_sym_10933 (G.small (auxDef_9061 w 1 aux_sym_9292)) 0 := by
      rw [eq_of_finset_lem_264 fun k _ => one_smul ℝ≥0 _, finset_eq_lem_60]
      exact finset_eq_lem_5 hK2 G.n
        (fun j => ℛ.aux_sym_3555 (C.aux_sym_8338 (G.n - j)) (G.aux_sym_10933 j) fun o => zmodDef_268 (w.aux_decl_33 1) (G.aux_sym_10933 j) (G.small (auxDef_9061 w 1 aux_sym_9292) j o))
        fun j hj => h_step_8116 ⟨j, hj⟩
    have hx := hdist
    rw [hb1, hb2] at hx
    have h_step_55775 : (aux_sym_4518 (Finset.range G.n) fun j =>
        ℛ.aux_sym_3555 (C.aux_sym_8338 (G.n - j)) (G.aux_sym_10933 j) (aux_decl_574 γ₀ (aux_decl_574 γ (G.X j)))).aux_sym_181 = 0 :=
      eq_zero_of_finset_lem_20 _ _ fun j hj => (ℛ.aux_sym_3123 _ (h_step_31216 ⟨j, Finset.mem_range.1 hj⟩) (aux_sym_1012 ⟨j, Finset.mem_range.1 hj⟩)
        (hu1 ⟨j, Finset.mem_range.1 hj⟩)).aux_sym_181
    have h_step_2419 : (finsetDef_205 ℛ G C.aux_sym_8338 G.aux_sym_10933 (G.small (auxDef_9061 w 1 aux_sym_9292)) 0).aux_sym_181 = 0 := by
      rw [finset_eq_lem_60]
      exact eq_zero_of_finset_lem_20 _ _ fun j hj => (ℛ.aux_sym_3123 _ (h_step_31216 ⟨j, Finset.mem_range.1 hj⟩)
        (aux_sym_1012 ⟨j, Finset.mem_range.1 hj⟩) (hu2 ⟨j, Finset.mem_range.1 hj⟩)).aux_sym_181
    have h_step_46732 : ∀ y : w.W.M.F, y.aux_sym_181 = 0 → y.aux_sym_2728 = y := fun y hy => by
      unfold aux_sym_6440.aux_sym_2728
      rw [hy, neg_zero, aux_sym_6440.aux_eq_lem_6083]
    have aux_sym_4595 : ∀ y : w.W.M.F, y.aux_sym_181 = 0 → (g.β.toNNReal • y).aux_sym_181 = 0 := fun y hy => by
      rw [aux_sym_6440.aux_sym_1080, hy, mul_zero]
    have hβ : (g.β.toNNReal : ℝ) = g.β := Real.coe_toNNReal _ g.fld_2271.le
    have h1 := (S.aux_sym_195.dist_nnreal_eq_zero_lem (g.β.toNNReal • aux_sym_4518 (Finset.range G.n) fun j =>
        ℛ.aux_sym_3555 (C.aux_sym_8338 (G.n - j)) (G.aux_sym_10933 j) (aux_decl_574 γ₀ (aux_decl_574 γ (G.X j))))
      (g.β.toNNReal • finsetDef_205 ℛ G C.aux_sym_8338 G.aux_sym_10933 (G.small (auxDef_9061 w 1 aux_sym_9292)) 0)).1
    rw [h_step_46732 _ (aux_sym_4595 _ h_step_55775), h_step_46732 _ (aux_sym_4595 _ h_step_2419), aux_sym_10020.dist_eq_of_nnreal_lem, hβ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hx g.fld_2271.le)

end aux_sym_10207.AuxNs316.AuxNs4043
