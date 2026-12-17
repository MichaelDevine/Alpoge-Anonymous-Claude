import Proofs.Matrix.MatrixDetFinset12

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open AuxNs6225 AuxNs6225.AuxStruct29 AuxNs6225.AuxNs1402.AuxNs77 MatrixDetNs31
open AuxNs6225.aux_sym_170 (detISupProdDef)

namespace MatrixDetNs32

variable {P : Type} [AuxNs32 P] {V : P → Type} (al : aux_decl_1014) (aux_sym_1403 : aux_decl_504) (mm : matrixDef_182) (aux_sym_10673 : auxDef_3977)
  {g r s M : P → ℕ}

theorem aux_lem_14150 (hg : AuxNs5212 g) (w : ℕ) : AuxNs5212 fun π => dim (g π) w := (AuxNs5212.const _).mul hg.aux_sym_60

theorem aux_lem_26482 (hr : AuxNs5212 r) (hM : AuxNs5212 M) : AuxNs1384 fun π => AuxNs3202 (r π) (M π) :=
  ((AuxNs1384.fin hr).aux_lem_54 (AuxNs1384.fin hM)).aux_decl_100 (AuxNs1384.fin hr)

include al

theorem of_matrix_lem_301 (hr : AuxNs5212 r) (A A' : ∀ π, Matrix (Fin (r π)) (Fin (M π)) (V π)) (x : ∀ π, AuxNs3202 (r π) (M π))
    (j : ∀ π, Fin (M π)) : aux_sym_9507 V fun π τ => aux_decl_24 ((A π).map τ.φ) ((A' π).map τ.φ) (x π) (j π) :=
  al.det (M := fun π τ => (((A π).map τ.φ).submatrix id (x π).1).updateCol (x π).2 fun l => (A' π).map τ.φ l (j π))
    hr fun _ _ ρ _ i => of_matrix_lem_183 al (fun π τ => ((A (ρ π)).map τ.φ).submatrix id (x (ρ π)).1)
      (fun π τ l => (A' (ρ π)).map τ.φ l (j (ρ π))) _ _ _
      (al.atom fun π => A (ρ π) (i π).1 ((x (ρ π)).1 (i π).2)) (al.atom fun π => A' (ρ π) (i π).1 (j (ρ π)))

theorem aux_lem_19698 (hg : AuxNs5212 g) (z : ∀ π, aux_sym_2427 (V π) (g π) (s π) (M π)) (t : ∀ π, AuxNs2322 (g π) (M π))
    (j : ∀ π, Fin (M π)) : aux_sym_9507 V fun π τ => ((z π).map τ.φ).row (t π) (j π) :=
  have h := aux_lem_14150 hg
  al.mul (al.sub
    (al.mul (of_matrix_lem_301 al (h 7) (fun π => (z π).B) (fun π => (z π).B) (fun π => (t π).1) j)
      (of_matrix_lem_301 al (h 7) (fun π => (z π).B) (fun π => (z π).B') (fun π => (t π).2.1) j))
    (al.mul (of_matrix_lem_301 al (h 7) (fun π => (z π).B) (fun π => (z π).B) (fun π => (t π).2.1) j)
      (of_matrix_lem_301 al (h 7) (fun π => (z π).B) (fun π => (z π).B') (fun π => (t π).1) j)))
    (of_matrix_lem_301 al (h 17) (fun π => (z π).C) (fun π => (z π).C) (fun π => (t π).2.2) j)

include aux_sym_1403 aux_sym_10673

theorem of_matrix_lem_121 (hr : AuxNs5212 r) (hs : AuxNs5212 s) (hM : AuxNs5212 M) (A : ∀ π, Matrix (Fin (r π)) (Fin (M π)) (V π))
    (b : ∀ π, Fin (s π) → V π) (ξ : ∀ π, Fin (M π) → V π) (w : ℕ) (x : ∀ π, AuxNs3202 (r π) (M π)) :
    aux_sym_87 V fun π τ => aux_decl_215 τ.v ((A π).map τ.φ) (wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) w) (x π) :=
  aux_sym_1403.inv (aux_sym_1403.many (f := fun π τ j => τ.v (aux_decl_24 ((A π).map τ.φ) ((A π).map τ.φ) (x π) j) *
    wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) w j) (AuxNs1384.fin hM) fun _ _ ρ hρ j => aux_sym_1403.mul
      (aux_sym_1403.atom (of_matrix_lem_301 al (hr.comp hρ) (fun π => A (ρ π)) (fun π => A (ρ π)) (fun π => x (ρ π)) j))
      (aux_sym_10673 _ _ _ _ (fun _ => w) (fun π => b (ρ π)) (fun π => ξ (ρ π)) j (hs.comp hρ) (.const w))).1

theorem aux_lem_29069 (hg : AuxNs5212 g) (hs : AuxNs5212 s) (hM : AuxNs5212 M) (z : ∀ π, aux_sym_2427 (V π) (g π) (s π) (M π))
    (t : ∀ π, AuxNs2322 (g π) (M π)) : aux_sym_87 V fun π τ => ((z π).map τ.φ).aux_sym_631 τ.v (t π) :=
  have h := aux_lem_14150 hg
  aux_sym_1403.mul (aux_sym_1403.mul
    (of_matrix_lem_121 al aux_sym_1403 aux_sym_10673 (h 7) hs hM (fun π => (z π).B) (fun π => (z π).b) (fun π => (z π).ξ) 7 fun π => (t π).1)
    (of_matrix_lem_121 al aux_sym_1403 aux_sym_10673 (h 7) hs hM (fun π => (z π).B) (fun π => (z π).b) (fun π => (z π).ξ) 7 fun π => (t π).2.1))
    (of_matrix_lem_121 al aux_sym_1403 aux_sym_10673 (h 17) hs hM (fun π => (z π).C) (fun π => (z π).b) (fun π => (z π).ξ) 17 fun π => (t π).2.2)

include mm

omit al aux_sym_1403 in
theorem of_matrix_lem_343 (hr : AuxNs5212 r) (hs : AuxNs5212 s) (hM : AuxNs5212 M) (z : ∀ π, aux_sym_2427 (V π) (g π) (s π) (M π)) (w : ℕ)
    (A : ∀ π (τ : AuxNs147 (V π)), Matrix (Fin (r π)) (Fin (M π)) τ.k)
    (hA : auxDef_8058 (fun π => Fin (r π) × Fin (M π)) fun _ _ ρ j =>
      aux_sym_9507 (fun π => V (ρ π)) fun π τ => A (ρ π) τ (j π).1 (j π).2) :
    aux_sym_87 V fun π τ => detISupProdDef τ.v (A π τ) (wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ w) :=
  (mm P V _ r A (fun π τ => wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ w) hr (AuxNs1384.fin hM) hA fun _ _ ρ hρ j =>
    aux_sym_10673 _ _ _ _ (fun _ => w) (fun π => (z (ρ π)).b) (fun π => (z (ρ π)).ξ) j (hs.comp hρ) (.const w)).1

theorem aux_lem_26915 (hg : AuxNs5212 g) (hs : AuxNs5212 s) (hM : AuxNs5212 M) (z : ∀ π, aux_sym_2427 (V π) (g π) (s π) (M π)) :
    aux_sym_87 V fun π τ => ((z π).map τ.φ).aux_sym_7269 τ.v :=
  have h := aux_lem_14150 hg
  (aux_sym_1403.many (I := fun π => Fin (dim (g π) 32) → AuxNs2322 (g π) (M π))
    (f := fun π τ a => detISupProdDef τ.v (((z π).map τ.φ).row.submatrix a id) (wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ 32) *
      ∏ i, ((z π).map τ.φ).aux_sym_631 τ.v (a i))
    ((AuxNs1384.fin (h 32)).aux_lem_54 ((aux_lem_26482 (h 7) hM).aux_decl_100 ((aux_lem_26482 (h 7) hM).aux_decl_100 (aux_lem_26482 (h 17) hM))))
    fun _ _ ρ hρ a => aux_sym_1403.mul
      (of_matrix_lem_343 mm aux_sym_10673 ((h 32).comp hρ) (hs.comp hρ) (hM.comp hρ) (fun π => z (ρ π)) 32
        (fun π τ => ((z (ρ π)).map τ.φ).row.submatrix (a π) id) fun _ _ ρ' h_step_39170 j =>
          aux_lem_19698 al (hg.comp (hρ.comp h_step_39170)) (fun π => z (ρ (ρ' π))) (fun π => a (ρ' π) (j π).1) fun π => (j π).2)
      ((aux_sym_1403.many (f := fun π τ i => ((z (ρ π)).map τ.φ).aux_sym_631 τ.v (a π i)) (AuxNs1384.fin ((h 32).comp hρ))
        fun _ _ ρ' h_step_39170 i => aux_lem_29069 al aux_sym_1403 aux_sym_10673 (hg.comp (hρ.comp h_step_39170)) (hs.comp (hρ.comp h_step_39170)) (hM.comp (hρ.comp h_step_39170))
          (fun π => z (ρ (ρ' π))) fun π => a (ρ' π) (i π)).2.2 fun _ => Finset.univ)).1

end MatrixDetNs32

open MatrixDetNs32 in
theorem aux_sym_2095 : auxDef_6214 := fun al aux_sym_1403 tr mm aux_sym_10673 _ _ _ _ _ _ z hg hs hM =>
  ⟨tr.neg (tr.log (of_matrix_lem_343 mm aux_sym_10673 hg hs hM z 1 (fun π τ => (z π).V₁.map τ.φ) fun _ _ ρ _ j =>
      al.atom fun π => (z (ρ π)).V₁ (j π).1 (j π).2)),
    tr.neg (tr.log (of_matrix_lem_343 mm aux_sym_10673 (aux_lem_14150 hg 2) hs hM z 2 (fun π τ => (z π).V₂.map τ.φ) fun _ _ ρ _ j =>
      al.atom fun π => (z (ρ π)).V₂ (j π).1 (j π).2)),
    tr.max tr.zero (tr.neg (tr.log (aux_lem_26915 al aux_sym_1403 mm aux_sym_10673 hg hs hM z)))⟩

end aux_sym_5167.aux_sym_7037
