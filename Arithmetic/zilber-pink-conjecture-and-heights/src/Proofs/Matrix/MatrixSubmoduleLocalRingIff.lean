import Proofs.Matrix.MatrixLocalRingRingHomMem
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566.AuxNs3190
open Matrix aux_sym_6671.L aux_sym_10 IsLocalRing
open aux_sym_7836 (AuxNs4060)
open aux_sym_4504 (aux_sym_2464 AuxNs1402 ex AuxNs6441)
variable {n l : ℕ} {H : AuxNs4060 n l} {Λ : AuxStruct24 l} {μ : Fin l → ℤ}
section
variable {R R' : Type} [CommRing R] [CommRing R'] {g u : aux_sym_5046 n R} {Z : aux_sym_3583 n R}
theorem aux_iff_lem_1697 : AuxNs6441 H μ g ↔ g ∈ AuxStruct242 H R (aux_sym_10149 μ) := forall₂_congr fun i j => imp_congr_left (by
  rw [← sub_neg, ← sub_dotProduct]; exact not_le.symm)
theorem aux_eq_lem_8174 (φ : R →+* R') (h : IsUnit (2 : R)) : φ.mapMatrix (ex H Z) = ex H fun i => φ (Z i) := by
  have h' : IsUnit (2 : R') := map_ofNat φ 2 ▸ h.map φ
  rw [ex, ex, map_add, map_add, map_one, aux_sym_10.aux_eq_lem_10227, ← aux_sym_10.aux_eq_lem_10227, ← map_pow, ← show φ (Ring.inverse 2) = Ring.inverse 2 from
    h'.mul_left_cancel (by rw [Ring.mul_inverse_cancel _ h', ← map_ofNat φ 2, ← map_mul, Ring.mul_inverse_cancel _ h, map_one])]
  exact congrArg _ (Matrix.ext fun _ _ => map_mul φ _ _)
theorem aux_eq_lem_839 (h : AuxNs1402 H μ Λ Z) : ad H.L R Z ∈ AuxStruct242 H R {v | v ⬝ᵥ μ = -1} := aux_sym_3170 fun i f => by_contra fun z => f (h i z).1
theorem aux_sym_8936 {A B : aux_sym_5046 n R} {a b : ℤ} (h : A ∈ AuxStruct242 H R {v | v ⬝ᵥ μ = a}) (k : B ∈ AuxStruct242 H R {v | v ⬝ᵥ μ = b}) :
    A * B ∈ AuxStruct242 H R {v | v ⬝ᵥ μ = a + b} := aux_mem_lem_1909 h k fun v p w q => (add_dotProduct v w μ).trans (congrArg₂ _ p q)
theorem aux_eq_lem_9077 (γ : AuxStruct77 H R) (c : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : u ∈ aux_sym_10408 H Λ ⊤ (-μ)) : ∃ Z, AuxNs1402 H μ Λ Z ∧ u = ex H Z := by
  refine aux_lem_13099 (P := fun u => ∃ Z, AuxNs1402 H μ Λ Z ∧ u = ex H Z) ⟨0, fun _ z => (z rfl).elim, by simp [ex, aux_eq_zero_lem_1359]⟩
    (fun i _ b a _ => ⟨a • Pi.single i 1, fun j z => ?_, by rw [ex, aux_sym_8511, smul_pow, smul_smul, x]⟩) ?_ h
  · obtain rfl : j = i := by_contra fun f => z (by simp [f])
    exact ⟨by have := b.2; have := abs_le.1 (c j); rw [dotProduct_neg] at *; omega, b.1⟩
  rintro _ _ ⟨Z, a, rfl⟩ ⟨Z', b, rfl⟩
  refine ⟨Z + Z', fun i z => (em (Z i = 0)).elim (fun f => b i fun f' => z (by simp [f, f'])) (a i), ?_⟩
  have t : ∀ {M : aux_sym_5046 n R}, M ∈ AuxStruct242 H R {v | v ⬝ᵥ μ = -1 + -1 + -1} → M = 0 := fun k => Matrix.ext fun i j => k i j fun f => by
    have := abs_le.1 (c i)
    have := abs_le.1 (c j)
    rw [Set.mem_setOf, sub_dotProduct] at f
    omega
  have t1 := t (aux_sym_8936 (aux_sym_8936 (aux_eq_lem_839 a) (aux_eq_lem_839 b)) (aux_eq_lem_839 b))
  have t2 := t (aux_sym_8936 (aux_sym_8936 (aux_eq_lem_839 a) (aux_eq_lem_839 a)) (aux_eq_lem_839 b))
  have cm := aux_eq_lem_5927 (L := H.L) Z Z'
  rw [show ad H.L R Z *ᵥ Z' = 0 from funext fun i => aux_sym_3569 (S' := {v | v ⬝ᵥ μ = -1}) (S'' := {v | v ⬝ᵥ μ = -1 + -1}) (aux_eq_lem_839 a)
    (fun j f => by_contra fun z => f (b j z).1) (fun v p w q => (add_dotProduct v w μ).trans (congrArg₂ _ p q)) i fun f => by
      have := abs_le.1 (c i)
      rw [Set.mem_setOf] at f
      omega, aux_eq_zero_lem_1359, eq_comm, sub_eq_zero] at cm
  have := Ring.mul_inverse_cancel _ γ.two
  simp only [ex, aux_sym_5935, sq, mul_add, add_mul, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, ← mul_assoc, t1, t2, ← cm,
    zero_mul, smul_zero, smul_add]
  linear_combination (norm := module) (-this) • (ad H.L R Z * ad H.L R Z')
theorem mem_of_ring_hom_lem_9 (φ : R →+* R') (h2 : IsUnit (2 : R)) (h : g ∈ aux_sym_3053 H Λ ⊤) : g.map φ ∈ aux_sym_3053 H Λ ⊤ :=
  let ⟨a, w, b, c⟩ := h; ⟨mem_of_ring_hom_subring_lem φ h2 (fun _ _ => trivial) a, w, fun i j f => (congrArg φ (b i j f)).trans φ.map_zero, c⟩
end
theorem aux_lem_16048 {K F : Type} [Field K] [Field F] (γ : aux_sym_2617 H K) (ι : K →+* F) {g : aux_sym_5046 n K} (h : g.map ι ∈ T H ⊤) : g ∈ T H ⊤ :=
  aux_mem_lem_1370 (aux_sym_6287 (Λ := ⊤) γ.d.aux_sym_8325) (aux_lem_18527 γ ι (aux_sym_10.aux_lem_7219 h))
theorem low : aux_sym_4504.auxDef_9967 := fun n l H σ => σ.aux_sym_9587.imp fun c h => ⟨h.1, fun Λ μ b F _ O v d ok k aux_sym_5336 aux_sym_5555 => by
  have γ : aux_sym_2617 H O.toSubring := ⟨(h.2 c le_rfl _ ok.aux_sym_303).1, (h.2 c le_rfl _ ok.aux_sym_303).2⟩
  have δ := (γ.map (residue _)).d.toAuxStruct77
  obtain ⟨M, m, rfl⟩ := aux_sym_10.aux_lem_1765 γ.d.two aux_sym_5336
  obtain ⟨M', m', e⟩ := aux_lem_3476 γ.d.toAuxStruct77 m
  have s : (residue _).mapMatrix M ∈ AuxStruct242 H _ (aux_sym_10149 μ) := aux_iff_lem_1697.1 fun i j f => (residue_eq_zero_iff _).2 ((aux_lem_21176 d _).2 (by
    have := aux_sym_5555 i j f
    rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val] at this))
  obtain ⟨u, u1, u', aux_sym_8753, y, aux_sym_2778, rfl⟩ := γ.x.aux_lem_17084 γ.d (ν := μ) m' ((isUnit_map_iff (residue _) _).1 (IsUnit.of_mul_eq_one
    (lead H μ ((residue _).mapMatrix M)) (by
      rw [aux_lem_25841, ← aux_lem_3076 (.inr (aux_mem_lem_1906 s).2), ← map_mul, mul_eq_one_comm.1 e, map_one, aux_lem_29572])))
  have cn : ∀ {y u : aux_sym_5046 n O.toSubring}, y ∈ G H (aux_sym_1389 Λ μ) ⊤ → u ∈ aux_sym_10408 H Λ ⊤ μ → y ∈ AuxStruct242 H _ (aux_sym_10149 μ) ∧ u ∈ AuxStruct242 H _ (aux_sym_10149 μ) :=
    fun p q => ⟨aux_sym_449 (aux_mem_lem_1235 p) fun _ f => f.2.ge, γ.d.toAuxStruct77.mem_of_subring_lem_8 q⟩
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := aux_lem_11867 γ.d.toAuxStruct77 u1
  obtain ⟨z', aux_sym_2634, aux_sym_6603⟩ := aux_lem_11867 γ.d.toAuxStruct77 aux_sym_8753
  obtain ⟨y', y2, h_step_28263⟩ := aux_lem_3476 γ.d.toAuxStruct77 aux_sym_2778
  have f : (residue _).mapMatrix z = 1 := sub_eq_zero.1 (aux_sym_9410 (S := aux_sym_10149 μ) (sub_mem (by
      rw [← left_inv_eq_right_inv (show y * u' * M * u = 1 from mul_eq_one_comm.1 (by
        rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e])) aux_sym_619, map_mul]
      exact aux_mem_lem_1909 (fun i j f => (congrArg (residue _) (aux_mem_lem_1909 (cn aux_sym_2778 aux_sym_8753).1 (cn aux_sym_2778 aux_sym_8753).2 (fun _ p _ q => add_mem p q) i j f)).trans
        (map_zero _)) s fun _ p _ q => add_mem p q) (aux_mem_lem_911 (zero_mem (aux_sym_10149 μ)) _))
    ((aux_sym_4018 δ).1 (mem_of_ring_hom_lem_22 _ γ.d.two aux_sym_7014)).2 fun v p q => by
      have : 0 ≤ v ⬝ᵥ μ := p
      have := q.2
      rw [dotProduct_neg] at this
      omega)
  obtain ⟨Z, a, rfl⟩ := aux_eq_lem_9077 γ.d.toAuxStruct77 b u1
  have lo : ∀ {R : Type} [CommRing R] (φ : O.toSubring →+* R), AuxNs1402 H μ Λ fun i => φ (Z i) := fun φ i z =>
    a i fun f => z ((congrArg φ f).trans φ.map_zero)
  refine ⟨_, lo O.toSubring.subtype, fun i => ?_, ?_⟩
  · have := congrArg (residue _).mapMatrix aux_sym_619
    rw [map_mul, f, mul_one, map_one, aux_eq_lem_8174 _ γ.d.two, ex, add_assoc, add_eq_left, sq] at this
    rw [div_eq_inv_mul, ← Units.val_inv_eq_inv_val]
    exact (aux_lem_21176 d _).1 ((residue_eq_zero_iff _).1 (congrFun (δ.inj (aux_sym_9410 (aux_eq_lem_839 (lo _)) ((eq_neg_of_add_eq_zero_left this).symm ▸
      neg_mem (Submodule.smul_mem _ _ (aux_sym_8936 (aux_eq_lem_839 (lo _)) (aux_eq_lem_839 (lo _))))) fun v p q => by
        rw [Set.mem_setOf] at p q
        omega)) i))
  rw [← aux_eq_lem_8174 _ γ.d.two, ← map_mul, left_inv_eq_right_inv (show M * ex H Z * (y * u') = 1 by
    rw [mul_assoc, ← mul_assoc _ y, e]) (aux_eq_lem_16063 h_step_28263 aux_sym_6603)]
  exact fun i j f => congrArg Subtype.val (aux_iff_lem_1697.2 (aux_mem_lem_1909 (cn y2 aux_sym_2634).2 (cn y2 aux_sym_2634).1 fun _ p _ q => add_mem p q) i j f)⟩

theorem aux_decl_173 : aux_sym_4504.auxDef_9611 := fun ext _ aux_sym_10648 lo co s => by
  have σ := s.hH.1
  obtain ⟨ε, c1, ε0, aux_sym_10648⟩ := aux_sym_10648 s
  obtain ⟨c2, -, lo⟩ := lo _ _ _ σ
  obtain ⟨aux_sym_10146, -, co⟩ := co _ _ _ σ
  obtain ⟨c0, -, h0⟩ := σ.aux_sym_9587
  obtain ⟨d, hd⟩ : ∃ d, d = s.s.N.factorial * ε.factorial := ⟨_, rfl⟩
  have d0 : 0 < d := hd ▸ by positivity
  obtain ⟨c, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ : ∃ c, d ∣ c ∧ 2 * d ≤ c ∧ c0 + c1 + c2 + aux_sym_10146 + 2 * ε < c :=
    ⟨d * (c0 + c1 + c2 + aux_sym_10146 + 2 * ε + 2), dvd_mul_right _ _, by nlinarith, by nlinarith⟩
  refine ⟨c, by omega, fun p e aux_sym_4847 hp Λ b ϱ B aux_sym_7898 tor it aux_sym_2926 => ?_⟩
  obtain ⟨F, E, aux_sym_10975⟩ := ext p e ε ε0 (by omega)
  obtain ⟨t, t1, h_step_25787, aux_sym_6612, r, sz, nn⟩ := aux_sym_10648 p e aux_sym_4847 (by omega) F E aux_sym_10975 Λ ϱ B tor aux_sym_2926
  subst aux_sym_4847
  obtain ⟨aux_sym_6643, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648⟩ := aux_sym_10975.base
  have pr := E.aux_sym_7164.2.2.2.2.1
  have u : ∀ c < p, IsUnit (c.factorial : E.W.toSubring) := fun c f => aux_sym_1175 E (pr.coprime_iff_not_dvd.2 fun z =>
    (pr.dvd_factorial.1 z).not_gt f).symm
  have γ : aux_sym_2617 e.H E.W.toSubring := ⟨(h0 c0 le_rfl _ (u _ (by omega))).1, (h0 c0 le_rfl _ (u _ (by omega))).2⟩
  have h_step_28931 := (aux_sym_8570 E γ).d.toAuxStruct77
  have h_step_31654 := (aux_sym_10862 E γ).d.toAuxStruct77
  have h_step_42162 := aux_sym_5207 E γ
  have h_step_37695 := (aux_sym_10862 E γ).map F.subtype
  have φ := aux_sym_1959 E.aux_sym_7164.2.1
  have aux_sym_3 : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => abs_le.2 (by have := e.hH.2.2 i; have := (e.s.w i).2; omega)
  have cc : ∀ g, e.C g = (g.map E.ι).map F.subtype := fun g => Matrix.ext fun _ _ => (aux_sym_6643 _).symm
  obtain ⟨r1, r2, aux_sym_1252⟩ := aux_eq_lem_10691 h_step_31654 aux_sym_6612
  obtain ⟨t', -, t2⟩ := aux_sym_10.aux_lem_10361 t1
  have aux_sym_9054 : ∀ j, e.AuxNs742 ϱ j → (h_step_25787⁻¹ * j.map E.ι * h_step_25787).map F.subtype = ϱ⁻¹ * e.C j * ϱ := fun j a => by
    rw [Matrix.map_mul, Matrix.map_mul, left_inv_eq_right_inv (aux_eq_lem_13814 F.subtype aux_sym_1252) (r.symm ▸ aux_eq_lem_16063
      (aux_eq_lem_10691 h_step_37695.d.toAuxStruct77 tor.1).2.1 t2), r, ← cc, ← mul_assoc, mul_assoc t', mul_assoc t', mul_assoc t', aux_eq_lem_8977 a.2 t1,
      aux_decl_336 (mul_eq_one_comm.1 t2)]
  have aux_sym_3391 : ∀ j, e.AuxNs742 ϱ j → h_step_25787⁻¹ * j.map E.ι * h_step_25787 ∈ T e.H ⊤ := fun j a => aux_lem_16048 (aux_sym_10862 E γ) F.subtype ((aux_sym_9054 j a).symm ▸ a.2)
  have aux_sym_3888 : ∀ j, e.AuxNs742 ϱ j → j ∈ G e.H Λ ⊤ := fun j a => aux_lem_18527 (aux_sym_8570 E γ) E.ι (by
    have := mul_mem (mul_mem aux_sym_6612 (aux_sym_10.aux_lem_7219 (aux_sym_3391 j a))) r1
    rwa [mul_assoc h_step_25787⁻¹, aux_decl_336 r2, mul_assoc _ h_step_25787, r2, mul_one] at this)
  have bs : b.map E.σ = b := aux_sym_9490.symm ▸ it.1
  obtain ⟨h, h1, ⟨k, aux_sym_5336, aux_sym_5555⟩, s1, s2, aux_sym_7098, w, n1, y, aux_sym_2778, y2, h_step_28263⟩ := co Λ p ε _ _ E e.μ b h_step_25787 (by omega) aux_sym_3 (by
    have := aux_sym_7898.2
    rwa [inv_one, one_mul, Matrix.map_one _ (map_zero _) (map_one _), mul_one, ← aux_sym_3055, ← aux_sym_2416] at this) bs aux_sym_6612 (aux_sym_3391 b it) nn
  obtain ⟨h2, h3, h4⟩ := aux_eq_lem_10691 h_step_28931 h1
  have pp : ∀ j, e.AuxNs742 ϱ j → (∀ i, e.v.ν ((ϱ⁻¹ * e.C j * ϱ) i i - 1) < 1) → aux_sym_4504.aux_sym_918 E.O E.v (h_step_25787⁻¹ * j.map E.ι * h_step_25787) := by
    intro j a q i i'
    obtain ⟨δ, f⟩ := aux_eq_lem_6182 (aux_sym_3391 j a)
    replace q : e.v.ν (δ i - 1 : F) < 1 := by simpa [← aux_sym_9054 j a, f] using q i
    rw [f, ← diagonal_one, diagonal_sub, diagonal_apply]
    split_ifs
    · rw [div_eq_inv_mul, ← Units.val_inv_eq_inv_val]
      refine (aux_lem_21176 E.aux_sym_7164.2.1 ⟨_, (aux_sym_4648 _).2 q.le⟩).1 fun z => z.exists_right_inv.elim fun x z => ?_
      have : e.v.ν ((δ i - 1 : F) * (x.1 : F)) = e.v.ν 1 := congrArg (fun a : E.O => e.v.ν a.1) z
      rw [map_mul, map_one] at this
      exact (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) q ((aux_sym_4648 _).1 x.2)).ne this
    · simp
  refine ⟨h, ⟨h1, k, aux_sym_3055 ▸ aux_sym_5336, 1, one_mem _, by rw [mul_one, ← aux_sym_2416, ← aux_sym_9490, aux_sym_5555]⟩, fun i j => ?_, fun j a q =>
    ⟨_, aux_sym_3055 ▸ aux_lem_12449 le_top (s2 j (aux_sym_3888 j a) (pp j a q)), by rw [mul_assoc, aux_decl_336 h3]⟩, ⟨d * (p ^ d - 1),
      Nat.mul_pos d0 (Nat.sub_pos_of_lt (Nat.one_lt_pow d0.ne' pr.one_lt)), (Nat.mul_le_mul (Nat.lt_pow_self pr.one_lt).le
        (Nat.sub_le _ _)).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right pr.pos (by omega)),
      mul_dvd_mul (aux_sym_8407.mul_right _) ((dvd_pow_self _ (by omega)).trans (Finset.dvd_prod_of_mem (fun i => (p ^ i - 1) ^ c)
        (Finset.mem_Icc.2 ⟨d0, by omega⟩))), _, aux_sym_3055 ▸ aux_lem_12449 le_top aux_sym_7098, by rw [aux_decl_336 h3, aux_sym_9490, hd]⟩,
    ring_hom_mem_lem_4 h_step_37695 e.v.σ tor.1 (tor.2.2 _ fun a => (e.v.fr a).1) ((hd ▸ dvd_mul_right _ _ : _ ∣ d).trans aux_sym_8407), fun N => ?_⟩
  · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (show c1 * B + 1 ≤ c * (B + 1) by nlinarith)
    have := aux_iff_lem_981.1 (aux_lem_706 (pow_mem (natCast_mem E.O.toSubring p) q) (mul_mem (aux_iff_lem_981 (M := (p : F) ^ (c1 * B) • h_step_25787).2 sz)
      (aux_iff_lem_981 (M := (p : F) • (h_step_25787⁻¹ * h.map E.ι)).2 s1))) i j
    rw [smul_mul_smul_comm, aux_decl_336 r2, smul_smul, ← pow_succ, ← pow_add, add_comm, ← hq] at this
    rw [← aux_sym_3055, ← E.int, map_mul, map_pow, map_natCast]
    exact this
  have aux_sym_2887 : ∀ a ∈ E.O.toSubring, (E.s : F →+* F) a ∈ E.O.toSubring := fun a => (E.iso a).1.2
  have aux_sym_8367 : ∀ a : F, E.s (a / E.v) = E.s a / E.v := fun a => by rw [map_div₀, E.aux_sym_7594.2.1]
  obtain ⟨g1, ⟨k, aux_sym_5336, aux_sym_5555⟩, w, n1, y, aux_sym_2778, y2, q, aux_sym_1323, aux_sym_1492⟩ : e.aux_sym_6220 b N h ∈ G e.H Λ ⊤ ∧ (∃ k ∈ G e.H Λ E.W.toSubring,
      b * (e.aux_sym_6220 b N h).map E.σ = e.aux_sym_6220 b N h * (k * e.H.aux_sym_9569 e.μ E.ϖ)) ∧ ∃ w ∈ aux_sym_3053 e.H Λ ⊤, ∃ y ∈ G e.H Λ E.O.toSubring,
      aux_sym_4504.aux_sym_918 E.O E.v y ∧ ∃ q, AuxNs6441 e.H e.μ q ∧ (e.aux_sym_6220 b N h).map E.ι * y = h_step_25787 * w * q := by
    induction N with
    | zero => exact ⟨h1, ⟨k, aux_sym_5336, by rw [← aux_sym_5555, mul_assoc]; exact (aux_decl_336 h3 _).symm⟩, w, (aux_sym_10862 E γ).d.aux_mem_lem_177 n1, y, aux_sym_2778, y2, _, h_step_28263, by
        rw [mul_assoc _⁻¹]; exact (aux_decl_336 (aux_eq_lem_10691 h_step_31654 (mul_mem aux_sym_6612 n1.1)).2.1 _).symm⟩
    | succ N ih =>
      obtain ⟨g1, ⟨k, aux_sym_5336, aux_sym_5555⟩, w, n1, y, aux_sym_2778, y2, q, aux_sym_1323, aux_sym_1492⟩ := ih
      rw [aux_sym_4504.Loc.aux_sym_6220, ← aux_sym_9490]
      refine ⟨mul_mem (aux_sym_3888 b it) (mem_of_ring_hom_subring_lem (E.σ : e.K →+* e.K) h_step_28931.two (fun _ _ => trivial) g1),
        ⟨k.map E.σ, mem_of_ring_hom_subring_lem (E.σ : e.K →+* e.K) h_step_28931.two (aux_sym_8799 E) aux_sym_5336, by
          rw [mul_assoc, ← aux_eq_lem_16576, ← Matrix.map_mul, ← Matrix.map_mul, ← aux_sym_5555]⟩, _, aux_sym_3053.mul (aux_sym_3053.mul (aux_sym_3053.tor (aux_sym_3391 b it))
          ((aux_sym_10862 E γ).d.aux_mem_lem_177 ⟨aux_sym_5971 le_top (nn _ (.inl rfl)).1, (nn _ (.inl rfl)).2⟩)) (mem_of_ring_hom_lem_9 (E.s : F →+* F) h_step_31654.two n1),
        y.map E.s, mem_of_ring_hom_subring_lem _ h_step_31654.two aux_sym_2887 aux_sym_2778, fun i j => ?_, q.map E.s, fun i j f => (congrArg E.s (aux_sym_1323 i j f)).trans (map_zero _), ?_⟩
      · have := (E.iso _).1.2 (y2 i j)
        rwa [aux_sym_8367, Matrix.sub_apply, map_sub, show E.s ((1 : aux_sym_5046 _ F) i j) = _ from
          aux_sym_6188 (Matrix.map_one E.s (map_zero _) (map_one _)) i j] at this
      · rw [Matrix.map_mul, aux_sym_8737, mul_assoc, ← Matrix.map_mul, aux_sym_1492]
        simp only [Matrix.map_mul, mul_assoc, aux_decl_336 r2, RingHom.coe_coe]
  generalize e.aux_sym_6220 b N h = g at *
  have aux_sym_6544 := aux_sym_3053.mul (aux_sym_3053.tor t1) (mem_of_ring_hom_lem_9 F.subtype h_step_31654.two n1)
  refine ⟨_, aux_sym_3053.N h_step_37695.d.toAuxStruct77 aux_sym_6544, ?_⟩
  rintro _ a ⟨z, aux_sym_7014, rfl⟩ ⟨z', aux_sym_619, aux_sym_2634⟩
  rw [← aux_sym_3055] at aux_sym_7014 aux_sym_619
  obtain ⟨g2, -, aux_sym_8244⟩ := aux_eq_lem_10691 h_step_28931 g1
  obtain ⟨aux_sym_3657, -, aux_sym_9236⟩ := aux_eq_lem_10691 h_step_28931 aux_sym_5336
  obtain ⟨aux_sym_9215, h_step_20990, h_step_31393⟩ := aux_eq_lem_10691 h_step_31654 aux_sym_2778
  have aux_sym_6603 := aux_mem_lem_2546 E γ (γ.d.int (aux_decl_336 aux_sym_8244 z ▸ mul_mem g2 a) (aux_sym_10.aux_mem_lem_2079 γ.d.two aux_sym_7014))
  have h_step_14060 : e.H.aux_sym_9569 e.μ E.ϖ * z.map E.σ * e.H.aux_sym_9569 (-e.μ) E.ϖ = k⁻¹ * z * z' := by
    rw [← mul_one (_ * z'), ← aux_eq_lem_1721 (H := e.H) e.μ E.ϖ, ← mul_assoc, mul_assoc _ z', aux_sym_2416, ← aux_sym_2634, ← aux_sym_2416, ← aux_sym_9490, Matrix.map_mul,
      Matrix.mul_inv_rev, mul_assoc _ b, ← mul_assoc b, aux_sym_5555]
    simp only [mul_assoc, aux_decl_336 aux_sym_8244, aux_decl_336 aux_sym_9236, aux_decl_336 (aux_eq_lem_10691 h_step_28931 aux_sym_7014).2.1]
  obtain ⟨Z, l1, aux_sym_1247, aux_sym_2187⟩ := lo Λ e.μ aux_sym_3 F E.O E.v E.aux_sym_7164.2.1 ((aux_eq_lem_11576 ((u c2 (by omega)).map (aux_sym_2693 E))).imp fun _ f =>
    ⟨f.1, by simpa [mul_comm] using f.2⟩) _ (mul_mem aux_sym_9215 aux_sym_6603) fun i j f => by
      have a1 := aux_iff_lem_981.1 ((aux_iff_lem_235.1 y2).aux_sym_4629 (aux_mem_lem_800 h_step_42162 aux_sym_9215) (aux_mem_lem_800 h_step_42162 aux_sym_6603)) i j
      have a2 := (E.int _).2 (mul_mem (aux_sym_10.aux_mem_lem_2079 γ.d.two (h_step_14060 ▸ mul_mem (mul_mem (aux_lem_12449 le_top aux_sym_3657) aux_sym_7014) aux_sym_619) i j)
        (((aux_sym_1959 E.aux_sym_7164.1).pow (-1 - (e.H.wt i ⬝ᵥ e.μ + e.H.wt j ⬝ᵥ -e.μ))).2 (by rw [dotProduct_neg]; omega)))
      rw [aux_eq_lem_735, mul_assoc, ← Units.val_mul, ← _root_.zpow_add, add_sub_cancel, map_mul, aux_eq_lem_502, map_apply, ← E.aux_sym_7594.1] at a2
      replace a2 := mul_mem a2 ((φ.pow (ε - 1)).2 (by omega))
      rw [mul_assoc, ← Units.val_mul, ← _root_.zpow_add, show (ε : ℤ) * -1 + (ε - 1) = -1 by ring, _root_.zpow_neg_one,
        Units.val_inv_eq_inv_val, ← div_eq_mul_inv, ← aux_sym_8367] at a2
      convert sub_mem ((E.iso _).1.1 a2) a1 using 1
      rw [h_step_31393, one_mul, mul_one, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Units.val_inv_eq_inv_val, map_apply]
      ring
  refine ⟨fun i => F.subtype (Z i), fun i f => l1 i fun z => f ((congrArg _ z).trans (map_zero _)), fun i => ?_, ?_⟩
  · have v0 : 0 < e.v.ν (F.subtype E.v.1) := e.v.ν.pos ((map_ne_zero _).2 E.v.ne_zero)
    have : e.v.ν (F.subtype (Z i / E.v)) ≤ 1 := (aux_sym_4648 _).1 (aux_sym_1247 i)
    rw [map_div₀, map_div₀, div_le_one v0] at this
    refine (pow_le_pow_left₀ (e.v.ν.nonneg _) this c).trans ((pow_le_pow_of_le_one v0.le ((aux_sym_4648 _).1 φ.mem)
      (show ε ≤ c by omega)).trans_eq ?_)
    rw [← map_pow, ← map_pow, E.aux_sym_7164.2.2.2.1, map_natCast, e.v.hp.2]
  rw [← mul_assoc ϱ, ← r, ← Matrix.map_mul, inv_eq_right_inv (aux_eq_lem_13814 F.subtype (aux_eq_lem_10691 h_step_31654 (mul_mem aux_sym_6612 n1.1)).2.1), cc,
    ← aux_eq_lem_8174 _ h_step_31654.two, RingHom.mapMatrix_apply, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_mul (f := E.ι),
    ← aux_decl_336 h_step_20990 (z.map _), ← mul_assoc (g.map _), aux_sym_1492, mul_assoc _ q, aux_decl_336 (aux_eq_lem_10691 h_step_31654 (mul_mem aux_sym_6612 n1.1)).2.2, mul_assoc]
  exact fun i j f => (congrArg F.subtype (aux_iff_lem_1697.2 (aux_mem_lem_1909 (aux_iff_lem_1697.1 aux_sym_1323) (aux_iff_lem_1697.1 aux_sym_2187) fun _ p _ q => add_mem p q) i j f)).trans
    (map_zero _)
end aux_sym_6671.aux_sym_5566.AuxNs3190
