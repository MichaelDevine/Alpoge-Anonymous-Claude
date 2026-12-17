import Proofs.NumberField.NumberFieldMvpolyMatrixMem5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.AuxNs195
open Matrix MvPolynomial NumberField aux_sym_6671.AuxNs6498 aux_sym_1752 IsLocalRing
open Subring (inclusion)
open aux_sym_7961 (AuxNs199 aux_sym_10149)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {W : aux_sym_1752 D C s K} {l N : ℕ} {H : aux_sym_7836.AuxNs4060 s.N l} {p : ℕ} [hp : Fact p.Prime] {v : aux_sym_360 p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.AuxStruct249 v M R} {δ' : W.AuxStruct249 v M' R'} {a : AuxStruct121 v C s M} {b : AuxStruct121 v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : aux_sym_3583 D.n ℝ} {α : aux_sym_5046 D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}

theorem aux_decl_212 (A : W.AuxNs5052 H N) (P : W.AuxNs635 N v) (aux_sym_3403 : matrixRingHomDef_5) (aux_sym_8948 : auxDef_11580) (aux_sym_7045 : auxDef_13510) (aux_sym_9403 : powerSeriesRingHomComplexDef) (aux_sym_4832 : coprimeDef_2) (fib : auxDef_11671) (new : ringHomDef_24) (aux_sym_1018 : ringHomDef_87)
    (aux_sym_7916 : ringHomDef_51) {𝒢} (ok : W.ringHomDef_64 N 𝒢) (h' : AuxNs346 b δ' ι') (hα : aux_sym_10430 D D d α) (aux_sym_4684 : M' * d ^ 2 ∣ M) (cp : M.Coprime p) (m : y ∈ D.X) {x'}
    (t : b.aux_sym_7508 x' (aux_sym_79 α y) E) : ∃ a ∈ W.auxDef_38 v M, ∃ x η c, (∃ E, a.aux_sym_7508 x y E) ∧ RingHom.comp x η = x' ∧ Over a b η c α := by
  have aux_sym_6690 := P.aux_sym_2926 d α⁻¹ _ (aux_lem_33225 hα) (b.fr _ _ _ t).1
  rw [← aux_lem_12298, aux_eq_lem_14076 hα, aux_lem_7875] at aux_sym_6690
  obtain ⟨n1, aux_sym_6544, -⟩ := new _ _ _ _ W _ H _ A p v P
  obtain ⟨j, ε₀, t₀⟩ := n1 y aux_sym_6690
  obtain ⟨S, aux_sym_8942, cs, le⟩ := ((aux_sym_4832 _ _ _ _ W _ H _ A p v P j).2.2 δ'.j d α M hα cp).1 ((mul_dvd_mul_right δ'.aux_sym_8942.aux_sym_10587.1.2 _).trans aux_sym_4684)
  have t' := aux_sym_4421 h' t
  have pl : ∀ a : W.S δ'.j, W.aux_sym_9184 y (W.π α a) (x' (ι' (δ'.φ a))) := fun a => (A.pull d α hα y m _ _).2 (t'.aux_sym_81 δ'.aux_sym_8942.le a)
  obtain ⟨ε, h_step_22221⟩ := ring_hom_exists_lem v fun s u => (aux_iff_lem_1181 m).1 (le_of_subring_lem_2 aux_sym_8942.aux_sym_10587 (aux_le_lem_1590 A (A.aux_sym_78 t₀)) (le.trans (aux_le_lem_8333 (sup_le (sup_le (le_of_ring_hom_subring_lem t₀)
    fun _ ⟨a, u, e⟩ => (aux_iff_lem_1181 m).2 ⟨_, (x' _).2, e ▸ pl ⟨a, u⟩⟩) (aux_le_lem_10236 A m)))) u)
  obtain ⟨R₀, _, φ, g, x₀, aux_sym_4369, is, e₀⟩ := aux_sym_7649 aux_sym_9403 ok (ε.comp (inclusion aux_sym_8942.le))
  obtain ⟨Q₀, _, δ₀, -, x₁, rfl, rfl, -, -, -, t₁, -⟩ := aux_sym_6544 M j S aux_sym_8942 ε y R₀ φ g x₀ cp h_step_22221 aux_sym_4369 is e₀
  obtain ⟨Q, _, η, η', ζ, aux_sym_8744, cm, rfl, e, -⟩ := aux_sym_8948 _ Q₀ _ δ₀.aux_sym_8744.1 p _ R' v.V (δ₀.lam.comp
    (((W.π α : W.F →+* W.F).comp (W.S δ'.j).subtype).codRestrict δ₀.S fun a => cs.1 ⟨a, a.2, rfl⟩)) δ'.φ (maximalIdeal v.V) x₁ (x'.comp ι')
    hp.out (aux_lem_12338 A aux_sym_3403 δ') inferInstance (aux_sym_8811 v) aux_lem_8239 (RingHom.ext fun a => Subtype.ext ((t₁ ⟨W.π α a, _⟩).aux_lem_361 (pl a)))
  obtain ⟨δ₁, aux_sym_1403, t₂, -⟩ := (fib _ _ _ _ W _ H _ A p v P M Q (push δ₀ η aux_sym_8744 ζ t₁) M' R' δ').2 d α η' ζ y hα aux_sym_4684 cs
    (fun a c u => (RingHom.congr_fun cm a).symm.trans (congrArg (η.comp δ₀.lam) (Subtype.ext u))) t₁ (e ▸ t')
  obtain ⟨a, ι, h⟩ := mk A P aux_sym_7045 aux_sym_1018 δ₁
  obtain ⟨x, rfl, o⟩ := on aux_sym_7045 P h t₂
  obtain ⟨θ, c, k⟩ := eq_of_ring_hom_lem_27 A P aux_sym_7045 aux_sym_7916 h h' aux_sym_1403 e
  exact ⟨a, aux_sym_208 h, x, θ, c, o, k⟩

theorem aux_sym_10146 (aux_sym_3403 : matrixRingHomDef_5) (aux_sym_8948 : auxDef_11580) (aux_sym_7045 : auxDef_13510) (aux_sym_9403 : powerSeriesRingHomComplexDef) (reg : auxDef_9754) (aux_sym_4832 : coprimeDef_2) (fib : auxDef_11671) (new : ringHomDef_24) (aux_sym_1018 : ringHomDef_87) (aux_sym_7916 : ringHomDef_51) : aux_sym_6164 := by
  intro D C s K W l H N A p hp v P 𝒢 ok
  have fin : ∀ M : ℕ, M.Coprime p → ∃ 𝓕 ⊆ W.auxDef_38 v (3 * M), 𝓕.Finite ∧ ∀ y, auxDef_8790 v C y → ∃ a ∈ 𝓕, ∃ x E, a.aux_sym_7508 x y E := fun M c => by
    obtain ⟨n, R, _, δ, k, -⟩ := (new _ _ _ _ W _ H _ A p v P).2.2 𝒢 ok _ (aux_sym_1175 P c).1 (aux_sym_1175 P c).2
    choose a ι h using fun i => mk A P aux_sym_7045 aux_sym_1018 (δ i)
    refine ⟨Set.range a, Set.range_subset_iff.2 fun i => aux_sym_208 (h i), Set.finite_range a, fun y u => ?_⟩
    obtain ⟨i, x, t⟩ := k y u
    obtain ⟨x, -, o⟩ := on aux_sym_7045 P (h i) t
    exact ⟨_, ⟨i, rfl⟩, x, o⟩
  refine ⟨fun M y c u => ?_, fin, ?_, ?_, ?_⟩
  · obtain ⟨𝓕, w, -, k⟩ := fin M c
    exact (k y u).imp fun a h => ⟨w h.1, h.2⟩
  · rintro M d α y b ⟨R, _, δ, ι, h⟩ x' E c c' hα m t
    exact aux_decl_212 A P aux_sym_3403 aux_sym_8948 aux_sym_7045 aux_sym_9403 aux_sym_4832 fib new aux_sym_1018 aux_sym_7916 ok h hα dvd_rfl ((aux_sym_1175 P c).2.mul_left (c'.pow_left 2)) m t
  · rintro L M u c b ⟨R, _, δ, ι, h⟩ x' y E t
    exact aux_decl_212 A P aux_sym_3403 aux_sym_8948 aux_sym_7045 aux_sym_9403 aux_sym_4832 fib new aux_sym_1018 aux_sym_7916 ok h aux_lem_5485 (by simpa using u) (aux_sym_1175 P c).2 (aux_sym_4421 h t).aux_sym_208 ((aux_lem_7875 y).symm ▸ t)
  · rintro M a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ x x' y E E' t t'
    have F := fib _ _ _ _ W _ H _ A p v P M
    have t := aux_sym_4421 h t
    have t' := aux_sym_4421 h' t'
    obtain ⟨Q, _, δ₁, η, η', ζ, aux_sym_1403, aux_sym_7117, aux_sym_5370, cm, e, e'⟩ := (F R δ M R' δ').1 v.V (maximalIdeal v.V) (x.comp ι) (x'.comp ι') inferInstance
      (aux_sym_8811 v) aux_lem_8239 P.pr.2.2.1.toIsHausdorff fun l l' a b a' b' h1 h2 h3 h4 => Subtype.ext <|
        (congrArg₂ (· * ·) (eq_of_ring_hom_complex_lem_80 A (t.aux_sym_81 δ.aux_sym_8942.le) h1) (eq_of_ring_hom_complex_lem_80 A (t'.aux_sym_81 δ'.aux_sym_8942.le) h4)).trans
          (Eq.trans (by ring) (congrArg₂ (· * ·) (eq_of_ring_hom_complex_lem_80 A (t.aux_sym_81 δ.aux_sym_8942.le) h2) (eq_of_ring_hom_complex_lem_80 A (t'.aux_sym_81 δ'.aux_sym_8942.le) h3)).symm)
    have aux_sym_1247 : W.S δ'.j ≤ δ₁.S := aux_sym_5370 ▸ le_sup_right
    have t₁ : δ₁.aux_sym_6738 ζ y := aux_sym_3628.aux_sym_81 (ε := ((aux_sym_5049 v ζ).comp δ₁.lam).comp (inclusion aux_sym_5370.ge)) (aux_sym_3628.aux_decl_213 (fun r => by
      obtain ⟨u, w⟩ := aux_sym_1403.2.1 r
      have := t r
      rw [← e] at this
      exact (congrArg (fun z => W.aux_sym_9184 y r (ζ z : ℂ)) (w.trans (congrArg δ₁.lam (Subtype.ext (A.aux_eq_lem_9181 _))))).mp this) fun r => by
      have := t'.aux_sym_81 δ'.aux_sym_8942.le r
      rw [← e'] at this
      exact (congrArg (fun z => W.aux_sym_9184 y r (ζ z : ℂ)) (cm r ⟨r.1, aux_sym_1247 r.2⟩ rfl)).mp this) aux_sym_5370.le
    obtain ⟨δ₂, aux_sym_6072, t₂, k⟩ := (F Q δ₁ M R' δ').2 1 1 η' ζ y aux_lem_5485 (by simp) ⟨A.aux_eq_lem_11434.le.trans aux_sym_1247, fun r r' => by
      have := (reg _ _ _ _ W _ H _ A δ₁.j δ'.j).2.1 1 (one_mem _) r r'
      rw [Units.val_one, aux_sym_1308] at this
      exact this.imp (sup_le δ₁.aux_sym_8942.le aux_sym_1247 ·) (sup_le δ₁.aux_sym_8942.le aux_sym_1247 ·)⟩ (fun r r' u => cm r r' ((A.aux_eq_lem_9181 _).symm.trans u)) t₁
      (by rw [aux_lem_7875, e']; exact t')
    obtain ⟨c, ι₂, h₂⟩ := mk A P aux_sym_7045 aux_sym_1018 δ₂
    obtain ⟨z, rfl, o⟩ := on aux_sym_7045 P h₂ t₂
    obtain ⟨θ, g, aux_sym_5336, aux_sym_5555⟩ := eq_of_ring_hom_lem_27 A P aux_sym_7045 aux_sym_7916 h₂ h (k _ _ δ _ _ aux_sym_1403) e
    obtain ⟨θ', g', aux_sym_3657, aux_sym_9236⟩ := eq_of_ring_hom_lem_27 A P aux_sym_7045 aux_sym_7916 h₂ h' aux_sym_6072 e'
    exact ⟨c, aux_sym_208 h₂, θ, θ', g, g', z, aux_sym_5555, aux_sym_9236, aux_sym_5336, aux_sym_3657, o⟩

end aux_sym_6671.aux_sym_2206.AuxNs195
